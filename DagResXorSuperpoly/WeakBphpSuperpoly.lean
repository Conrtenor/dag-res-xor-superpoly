/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import DagResXorSuperpoly.VandermondeRmPromotion
import DagResXorSuperpoly.BphpHallClosure
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Perm

/-!
# Weak bit pigeonhole principle `BPHP(m → 2^ℓ)` with arbitrarily many pigeons

Generalization of `BphpGeneralDagSuperpoly.lean` from `2^ℓ + 1` pigeons to any number `m` of
pigeons.
The superpolynomial argument never uses the number of pigeons except through the ambient dimension
check `W_prom + d ≤ m * ℓ`, which holds whenever `6 * ℓ ≤ m` (in particular for `m ≥ 2^ℓ + 1`).

Content generated mechanically from the `2^ℓ + 1` development by replacing `Fin (2 ^ ell + 1)`
with `Fin m`; proofs are otherwise unchanged except where noted.
-/

namespace DagResXorSuperpoly.Weak

open DagResXorSuperpoly
open scoped BigOperators

open scoped BigOperators

/-! ### Part 1: Ambient Space, Affine Subspaces, and Unrestricted General `DAG Res(⊕)` -/

/-- Ambient `𝔽₂`-vector space `(𝔽₂^ℓ)^m` for `BPHP(m → 2^ℓ)`. -/
abbrev BphpVec (ell m : ℕ) := Fin m → Fin ell → ZMod 2

/-- Hole space `𝔽₂^ℓ` of cardinality `n = 2^ℓ`. -/
abbrev BphpHole (ell : ℕ) := Fin ell → ZMod 2

/-- Standard `𝔽₂` inner product on `BphpVec ell m`. -/
def bphpDot {ell m : ℕ} (a x : BphpVec ell m) : ZMod 2 :=
  ∑ i : Fin m, ∑ b : Fin ell, a i b * x i b

lemma bphpDot_add_right {ell m : ℕ} (a x y : BphpVec ell m) :
    bphpDot a (x + y) = bphpDot a x + bphpDot a y := by
  simp only [bphpDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma bphpDot_add_left {ell m : ℕ} (a b x : BphpVec ell m) :
    bphpDot (a + b) x = bphpDot a x + bphpDot b x := by
  simp only [bphpDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma bphpDot_smul_left {ell m : ℕ} (c : ZMod 2) (a x : BphpVec ell m) :
    bphpDot (c • a) x = c * bphpDot a x := by
  simp only [bphpDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma bphpDot_zero_left {ell m : ℕ} (x : BphpVec ell m) : bphpDot 0 x = 0 := by
  simp [bphpDot]

lemma bphpDot_comm {ell m : ℕ} (a x : BphpVec ell m) : bphpDot a x = bphpDot x a := by
  unfold bphpDot
  congr 1; ext i; congr 1; ext b; exact mul_comm _ _

/-- Non-empty affine subspace `H = (W, x₀) = {x | ∀ a ∈ W, ⟨a, x⟩ = ⟨a, x₀⟩}`. -/
structure BphpAff (ell m : ℕ) where
  W : Submodule (ZMod 2) (BphpVec ell m)
  x₀ : BphpVec ell m

/-- Membership predicate `x ∈ H`. -/
def BphpAff.mem {ell m : ℕ} (H : BphpAff ell m) (x : BphpVec ell m) : Prop :=
  ∀ a ∈ H.W, bphpDot a x = bphpDot a H.x₀

lemma BphpAff.x₀_mem {ell m : ℕ} (H : BphpAff ell m) : H.mem H.x₀ :=
  fun _ _ => rfl

/-- Standard basis vector `e_{p, b}` in `BphpVec ell m`. -/
def bphpBasisVec {ell m : ℕ} (p : Fin m) (b : Fin ell) : BphpVec ell m :=
  fun i j => if i = p ∧ j = b then 1 else 0

lemma bphpDot_basisVec {ell m : ℕ} (p : Fin m) (b : Fin ell) (x : BphpVec ell m) :
    bphpDot (bphpBasisVec p b) x = x p b := by
  unfold bphpDot bphpBasisVec
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hip
    apply Finset.sum_eq_zero
    intro j _
    simp [hip]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Linear map `a ↦ (x ↦ ⟨a, x⟩)` realizing dual functionals via `bphpDot`. -/
def bphpDotLinear {ell m : ℕ} : BphpVec ell m →ₗ[ZMod 2] Module.Dual (ZMod 2) (BphpVec ell m) where
  toFun a :=
    { toFun := fun x => bphpDot a x
      map_add' := fun x y => bphpDot_add_right a x y
      map_smul' := fun c x => by
        rw [bphpDot_comm, bphpDot_smul_left, bphpDot_comm]; rfl }
  map_add' a b := LinearMap.ext (fun x => bphpDot_add_left a b x)
  map_smul' c a := LinearMap.ext (fun x => bphpDot_smul_left c a x)

lemma bphpDotLinear_bijective {ell : ℕ} :
    Function.Bijective (bphpDotLinear (ell := ell) (m := m)) := by
  have hinj : Function.Injective (bphpDotLinear (ell := ell) (m := m)) := by
    intro a₁ a₂ h
    funext p b
    have := LinearMap.congr_fun h (bphpBasisVec p b)
    change bphpDot a₁ (bphpBasisVec p b) = bphpDot a₂ (bphpBasisVec p b) at this
    rw [bphpDot_comm a₁, bphpDot_basisVec, bphpDot_comm a₂, bphpDot_basisVec] at this
    exact this
  have hsurj : Function.Surjective (bphpDotLinear (ell := ell) (m := m)) := by
    intro f
    refine ⟨fun p b => f (bphpBasisVec p b), LinearMap.ext (fun x => ?_)⟩
    change bphpDot (fun p b => f (bphpBasisVec p b)) x = f x
    have hx : x = ∑ p : Fin m, ∑ b : Fin ell, x p b • bphpBasisVec p b := by
      funext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bphpBasisVec]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi
        apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, bphpDot]
    congr 1; ext i; congr 1; ext b; exact mul_comm _ _
  exact ⟨hinj, hsurj⟩

/-- **Semantic `WEAK` implies dual inclusion:**
If `H₁ ⊆ H₂` as non-empty affine subspaces, then `H₂.W ≤ H₁.W`. -/
lemma bphpAff_subset_imp_W_le {ell m : ℕ} {H₁ H₂ : BphpAff ell m}
    (hsub : ∀ x, H₁.mem x → H₂.mem x) : H₂.W ≤ H₁.W := by
  intro a ha
  by_contra ha1
  -- Build a linear functional `f` vanishing on `H₁.W` with `f a = 1`.
  have hmk : H₁.W.mkQ a ≠ 0 := fun h0 => ha1 ((Submodule.Quotient.mk_eq_zero H₁.W).mp h0)
  let eSpan := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (BphpVec ell m ⧸ H₁.W) (H₁.W.mkQ a) hmk
  let qf : Submodule.span (ZMod 2) {H₁.W.mkQ a} →ₗ[ZMod 2] ZMod 2 := eSpan.symm.toLinearMap
  obtain ⟨g, hg⟩ := qf.exists_extend
  let f : Module.Dual (ZMod 2) (BphpVec ell m) := g.comp H₁.W.mkQ
  obtain ⟨d, hd⟩ := bphpDotLinear_bijective.2 f
  have hd_dot : ∀ u : BphpVec ell m, bphpDot u d = f u := fun u => by
    rw [bphpDot_comm]
    exact LinearMap.congr_fun hd u
  have hd_W1 : ∀ w ∈ H₁.W, bphpDot w d = 0 := fun w hw => by
    rw [hd_dot]
    change g (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero H₁.W).mpr hw, map_zero]
  have hd_a : bphpDot a d = 1 := by
    rw [hd_dot]
    change g (H₁.W.mkQ a) = 1
    have hmem : H₁.W.mkQ a ∈ Submodule.span (ZMod 2) {H₁.W.mkQ a} :=
      Submodule.subset_span (Set.mem_singleton _)
    have h1 := LinearMap.congr_fun hg ⟨H₁.W.mkQ a, hmem⟩
    change g (H₁.W.mkQ a) = qf ⟨H₁.W.mkQ a, hmem⟩ at h1
    rw [h1]
    have h2 : eSpan 1 = ⟨H₁.W.mkQ a, hmem⟩ := by
      apply Subtype.ext
      change (1 : ZMod 2) • H₁.W.mkQ a = H₁.W.mkQ a
      exact one_smul _ _
    rw [← h2]
    exact eSpan.symm_apply_apply 1
  -- Both `H₁.x₀` and `H₁.x₀ + d` lie in `H₁`, hence in `H₂`.
  have hmem0 : H₂.mem H₁.x₀ := hsub H₁.x₀ H₁.x₀_mem
  have hmem1 : H₂.mem (H₁.x₀ + d) := hsub (H₁.x₀ + d) (fun w hw => by
    rw [bphpDot_add_right, hd_W1 w hw, add_zero])
  have heq0 := hmem0 a ha
  have heq1 := hmem1 a ha
  rw [bphpDot_add_right, heq0, hd_a] at heq1
  have h10 : (1 : ZMod 2) = 0 := by
    have hadd : bphpDot a H₂.x₀ + 1 + bphpDot a H₂.x₀ = bphpDot a H₂.x₀ + bphpDot a H₂.x₀ :=
      congrArg (fun z => z + bphpDot a H₂.x₀) heq1
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add] at hadd
    exact hadd
  exact one_ne_zero h10

/-- The `BPHP` collision axiom `A_{p, q} = {x | x p = x q}` as a `BphpAff ell m`. -/
def bphpCollisionW {ell m : ℕ} (p q : Fin m) : Submodule (ZMod 2) (BphpVec ell m) :=
  Submodule.span (ZMod 2) (Set.range (fun b : Fin ell => bphpBasisVec p b + bphpBasisVec q b))

def bphpAxiomAff {ell m : ℕ} (p q : Fin m) : BphpAff ell m :=
  ⟨bphpCollisionW (ell := ell) p q, 0⟩

lemma bphpAxiomAff_mem_iff {ell m : ℕ} (p q : Fin m) (x : BphpVec ell m) :
    (bphpAxiomAff (ell := ell) p q).mem x ↔ x p = x q := by
  constructor
  · intro h
    funext b
    have hmem : bphpBasisVec p b + bphpBasisVec q b ∈ (bphpAxiomAff (ell := ell) p q).W :=
      Submodule.subset_span ⟨b, rfl⟩
    have h0 := h _ hmem
    change bphpDot (bphpBasisVec p b + bphpBasisVec q b) x =
      bphpDot (bphpBasisVec p b + bphpBasisVec q b) 0 at h0
    rw [bphpDot_add_left, bphpDot_basisVec, bphpDot_basisVec, bphpDot_comm, bphpDot_zero_left] at h0
    exact CharTwo.add_eq_zero.mp h0
  · intro hxy a ha
    change bphpDot a x = bphpDot a 0
    rw [bphpDot_comm a 0, bphpDot_zero_left]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨b, rfl⟩
      rw [bphpDot_add_left, bphpDot_basisVec, bphpDot_basisVec, hxy]
      exact CharTwo.add_self_eq_zero _
    · exact bphpDot_zero_left x
    · intro u v _ _ hu hv
      rw [bphpDot_add_left, hu, hv, add_zero]
    · intro c u _ hu
      rw [bphpDot_smul_left, hu, mul_zero]

/-- Root empty-clause affine subspace `(⊥, 0) = 𝔽₂^N`. -/
def bphpRootAff (ell m : ℕ) : BphpAff ell m := ⟨⊥, 0⟩

lemma bphpRootAff_mem {ell m : ℕ} (x : BphpVec ell m) : (bphpRootAff ell m).mem x := by
  intro a ha
  change a ∈ (⊥ : Submodule (ZMod 2) (BphpVec ell m)) at ha
  simp only [Submodule.mem_bot] at ha
  subst ha
  simp [bphpDot_zero_left]

/-- Rule justifying node `i` in an **Unrestricted General `DAG Res(⊕)`** refutation of `BPHP`. -/
inductive BphpRule {ell m : ℕ} (S : ℕ) (nodes : Fin S → BphpAff ell m) (i : Fin S) : Type
  | axiom_step (p q : Fin m) (hpq : p ≠ q)
      (heq : nodes i = bphpAxiomAff (ell := ell) p q) : BphpRule S nodes i
  | weak_step (u : Fin S) (hu : u.val < i.val)
      (hsub : ∀ x, (nodes i).mem x → (nodes u).mem x) : BphpRule S nodes i
  | res_step (u₁ u₂ : Fin S) (hu₁ : u₁.val < i.val) (hu₂ : u₂.val < i.val)
      (a : BphpVec ell m)
      (hW₁ : (nodes u₁).W = (nodes i).W ⊔ Submodule.span (ZMod 2) {a})
      (hW₂ : (nodes u₂).W = (nodes i).W ⊔ Submodule.span (ZMod 2) {a})
      (hcov : ∀ x, (nodes i).mem x → (nodes u₁).mem x ∨ (nodes u₂).mem x) :
      BphpRule S nodes i

/-- An **Unrestricted General `DAG Res(⊕)`** refutation of `BPHP(m → 2^ℓ)` of size `S`. -/
structure BphpDagResXor (ell m : ℕ) where
  size : ℕ
  nodes : Fin size → BphpAff ell m
  rule : ∀ i : Fin size, BphpRule size nodes i
  root : Fin size
  is_root : nodes root = bphpRootAff ell m

/-! ### Part 2: Universal Upward-Closed Filter Lower Bound -/

/-- Crossing predicate: `𝒰` crosses `RES` node `i` of `P`. -/
def IsResCrossing {ell m : ℕ} (P : BphpDagResXor ell m)
    (𝒰 : BphpAff ell m → Prop) (i : Fin P.size) : Prop :=
  match P.rule i with
  | .res_step u₁ u₂ _ _ _ _ _ _ =>
      𝒰 (P.nodes i) ∧ ¬ 𝒰 (P.nodes u₁) ∧ ¬ 𝒰 (P.nodes u₂)
  | _ => False

/-- **Upward-Closed Filter Witness Lemma:** Every upward-closed, axiom-free filter `𝒰` containing
`(⊥, 0)` must be crossed at some `RES` node `i` of `P`. -/
theorem exists_res_crossing {ell m : ℕ} (P : BphpDagResXor ell m)
    (𝒰 : BphpAff ell m → Prop)
    (hroot : 𝒰 (bphpRootAff ell m))
    (hax : ∀ p q, p ≠ q → ¬ 𝒰 (bphpAxiomAff (ell := ell) p q))
    (hweak : ∀ H₁ H₂ : BphpAff ell m, (∀ x, H₁.mem x → H₂.mem x) → 𝒰 H₁ → 𝒰 H₂) :
    ∃ i : Fin P.size, IsResCrossing P 𝒰 i := by
  classical
  have haux : ∀ k : ℕ, ∀ i : Fin P.size, i.val ≤ k → 𝒰 (P.nodes i) →
      ∃ j : Fin P.size, IsResCrossing P 𝒰 j := by
    intro k
    induction k with
    | zero =>
      intro i hi hUi
      have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hi
      cases hr : P.rule i with
      | axiom_step p q hpq heq =>
        rw [heq] at hUi; exact absurd hUi (hax p q hpq)
      | weak_step u hu _ => omega
      | res_step u₁ _ hu₁ _ _ _ _ _ => omega
    | succ k ih =>
      intro i hi hUi
      cases hr : P.rule i with
      | axiom_step p q hpq heq =>
        rw [heq] at hUi; exact absurd hUi (hax p q hpq)
      | weak_step u hu hsub =>
        exact ih u (by omega) (hweak (P.nodes i) (P.nodes u) hsub hUi)
      | res_step u₁ u₂ hu₁ hu₂ a hW₁ hW₂ hcov =>
        by_cases h1 : 𝒰 (P.nodes u₁)
        · exact ih u₁ (by omega) h1
        · by_cases h2 : 𝒰 (P.nodes u₂)
          · exact ih u₂ (by omega) h2
          · refine ⟨i, ?_⟩
            unfold IsResCrossing
            rw [hr]
            exact ⟨hUi, h1, h2⟩
  refine haux P.root.val P.root le_rfl ?_
  rw [P.is_root]
  exact hroot

/-- Finite set of elements in `B` that cross `RES` node `i` under filter family `𝒰`. -/
noncomputable def bphpCrossers {ell m : ℕ} {α : Type*} (P : BphpDagResXor ell m) (B : Finset α)
    (𝒰 : α → BphpAff ell m → Prop) (i : Fin P.size) : Finset α := by
  classical
  exact B.filter (fun x => IsResCrossing P (𝒰 x) i)

/-- **Universal Upward-Closed Filter Size Bound:**
If every `RES` node is crossed by at most `M` elements of a finite test set `B`,
then `B.card ≤ P.size * M`. -/
theorem filter_size_lower_bound {ell m : ℕ} {α : Type*}
    (P : BphpDagResXor ell m) (B : Finset α)
    (𝒰 : α → BphpAff ell m → Prop)
    (hroot : ∀ x ∈ B, 𝒰 x (bphpRootAff ell m))
    (hax : ∀ x ∈ B, ∀ p q, p ≠ q → ¬ 𝒰 x (bphpAxiomAff (ell := ell) p q))
    (hweak : ∀ x ∈ B, ∀ H₁ H₂ : BphpAff ell m,
      (∀ y, H₁.mem y → H₂.mem y) → 𝒰 x H₁ → 𝒰 x H₂)
    (M : ℕ)
    (hbound : ∀ i : Fin P.size, (bphpCrossers P B 𝒰 i).card ≤ M) :
    B.card ≤ P.size * M := by
  classical
  have hcov : B ⊆ Finset.univ.biUnion (fun i : Fin P.size => bphpCrossers P B 𝒰 i) := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_res_crossing P (𝒰 x) (hroot x hx) (hax x hx) (hweak x hx)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [bphpCrossers, Finset.mem_filter]
    exact ⟨hx, hi⟩
  calc B.card
      ≤ (Finset.univ.biUnion (fun i : Fin P.size => bphpCrossers P B 𝒰 i)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ i : Fin P.size, (bphpCrossers P B 𝒰 i).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin P.size, M := Finset.sum_le_sum (fun i _ => hbound i)
    _ = P.size * M := by simp


/-! ## Superpolynomial part (generalized from `BphpGeneralDagSuperpoly.lean`) -/


open scoped BigOperators

/-! ### Part 1: Isometric Transfer from `BphpVec ell m` to `Fin ((2^ell + 1) * ell) → ZMod 2` -/

/-- Ambient bit-dimension `N = m * ℓ` of `BPHP(m → 2^ℓ)`. -/
abbrev bphpDim (ell m : ℕ) : ℕ := m * ell

/-- `𝔽₂`-linear isomorphism `BphpVec ell m ≃ₗ[ZMod 2] (Fin (bphpDim ell m) → ZMod 2)`. -/
def bphpToVec {ell m : ℕ} : BphpVec ell m ≃ₗ[ZMod 2] (Fin (bphpDim ell m) → ZMod 2) where
  toFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun y p b := y (finProdFinEquiv (p, b))
  left_inv x := by funext p b; simp
  right_inv y := by funext k; dsimp; rw [finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bphpToVec_dot {ell m : ℕ} (a x : BphpVec ell m) :
    vecDot (bphpToVec a) (bphpToVec x) = bphpDot a x := by
  unfold vecDot bphpDot
  have h1 : ∑ k : Fin (bphpDim ell m), bphpToVec a k * bphpToVec x k =
      ∑ pb : Fin m × Fin ell, a pb.1 pb.2 * x pb.1 pb.2 := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => ?_
    rfl
  rw [h1, Fintype.sum_prod_type]

/-- Transfer a `BphpAff ell m` to an `AffSub (bphpDim ell m)`. -/
def bphpToAff {ell m : ℕ} (H : BphpAff ell m) : AffSub (bphpDim ell m) :=
  ⟨H.W.map bphpToVec.toLinearMap, bphpToVec H.x₀⟩

lemma bphpToAff_codim {ell m : ℕ} (H : BphpAff ell m) :
    (bphpToAff H).codim = Module.finrank (ZMod 2) H.W := by
  unfold AffSub.codim bphpToAff
  exact LinearEquiv.finrank_map_eq bphpToVec H.W

lemma bphpToAff_mem_iff {ell m : ℕ} (H : BphpAff ell m) (x : BphpVec ell m) :
    bphpToVec x ∈ (bphpToAff H).points ↔ H.mem x := by
  rw [AffSub.mem_points]
  unfold BphpAff.mem bphpToAff
  constructor
  · intro h a ha
    have h1 := h (bphpToVec a) ⟨a, ha, rfl⟩
    simpa [bphpToVec_dot] using h1
  · rintro h _ ⟨a, ha, rfl⟩
    simpa [bphpToVec_dot] using h a ha

/-! ### Part 2: Supermodular Hall-Closure Properties & Collision Count Bound -/

/-- Canonical choice of unique maximal Hall-closure `Cl_τ(W)`. -/
noncomputable def hallCl {ell m : ℕ} (tau : ℕ) (W : Submodule (ZMod 2) (BphpVec ell m)) :
    Finset (Fin m) :=
  Classical.choose (exists_hallClosure W (tau : ℝ))

lemma hallCl_spec {ell m : ℕ} (tau : ℕ) (W : Submodule (ZMod 2) (BphpVec ell m)) :
    IsHallClosure W (tau : ℝ) (hallCl tau W) :=
  Classical.choose_spec (exists_hallClosure W (tau : ℝ))

lemma hallCl_mono {ell m : ℕ} (tau : ℕ) {W₁ W₂ : Submodule (ZMod 2) (BphpVec ell m)}
    (hle : W₁ ≤ W₂) :
    hallCl tau W₁ ⊆ hallCl tau W₂ :=
  hallClosure_mono hle (hallCl_spec tau W₁) (hallCl_spec tau W₂)

/-- Size bound: `tau * |Cl_τ(W)| ≤ dim(W)`. -/
lemma hallCl_card_mul_le {ell m : ℕ} (tau : ℕ) (W : Submodule (ZMod 2) (BphpVec ell m)) :
    tau * (hallCl tau W).card ≤ Module.finrank (ZMod 2) W := by
  have hge := (hallCl_spec tau W).1 ∅
  have h0 : hallScore W (tau : ℝ) ∅ = 0 := by
    unfold hallScore dimInterVC
    have hbot : W ⊓ blockSupportSubmodule (ell := ell) (∅ : Finset (Fin m)) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      funext p
      exact hv.2 p (Finset.notMem_empty p)
    rw [hbot, finrank_bot]; simp
  rw [h0] at hge
  unfold hallScore at hge
  have hreal : (tau : ℝ) * ((hallCl tau W).card : ℝ) ≤ (dimInterVC W (hallCl tau W) : ℝ) := by
    linarith
  have hnat : tau * (hallCl tau W).card ≤ dimInterVC W (hallCl tau W) := by exact_mod_cast hreal
  have hdim : dimInterVC W (hallCl tau W) ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_mono inf_le_left
  exact le_trans hnat hdim

/-- Every vector in `bphpCollisionW p q` vanishes outside `{p, q}` and satisfies `v p = v q`. -/
lemma mem_bphpCollisionW_props {ell m : ℕ} {p q : Fin m} (hpq : p ≠ q)
    {v : BphpVec ell m} (hv : v ∈ bphpCollisionW (ell := ell) p q) :
    (∀ r, r ≠ p → r ≠ q → v r = 0) ∧ v p = v q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨b, rfl⟩
    refine ⟨fun r hrp hrq => ?_, ?_⟩
    · funext j; simp [bphpBasisVec, hrp, hrq]
    · funext j; simp [bphpBasisVec, hpq, hpq.symm]
  · exact ⟨fun _ _ _ => rfl, rfl⟩
  · intro u w _ _ hu hw
    exact ⟨fun r hrp hrq => by simp [hu.1 r hrp hrq, hw.1 r hrp hrq],
      by simp [hu.2, hw.2]⟩
  · intro c u _ hu
    exact ⟨fun r hrp hrq => by simp [hu.1 r hrp hrq], by simp [hu.2]⟩

/-- For `p ≠ q`, `finrank (bphpCollisionW p q) = ell`. -/
lemma finrank_bphpCollisionW {ell m : ℕ} {p q : Fin m} (hpq : p ≠ q) :
    Module.finrank (ZMod 2) (bphpCollisionW (ell := ell) p q) = ell := by
  have hli : LinearIndependent (ZMod 2)
      (fun b : Fin ell => bphpBasisVec (ell := ell) p b + bphpBasisVec q b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hpb := congrFun (congrFun hc p) b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hpb
    rw [Finset.sum_eq_single b] at hpb
    · simpa [bphpBasisVec, hpq] using hpb
    · intro j _ hjb
      simp [bphpBasisVec, hpq, Ne.symm hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  unfold bphpCollisionW
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- If `¬(p ∈ S ∧ q ∈ S)` with `p ≠ q`, then `bphpCollisionW p q ⊓ V_S = ⊥`. -/
lemma bphpCollisionW_inf_blockSupport_eq_bot {ell m : ℕ} {p q : Fin m} (hpq : p ≠ q)
    {S : Finset (Fin m)} (hnot : ¬ (p ∈ S ∧ q ∈ S)) :
    bphpCollisionW (ell := ell) p q ⊓ blockSupportSubmodule S = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hout, hpq_eq⟩ := mem_bphpCollisionW_props hpq hv.1
  have hv_zero : v p = 0 ∧ v q = 0 := by
    by_cases hp : p ∈ S
    · have hq : q ∉ S := fun h => hnot ⟨hp, h⟩
      have hvq : v q = 0 := hv.2 q hq
      exact ⟨hpq_eq.trans hvq, hvq⟩
    · have hvp : v p = 0 := hv.2 p hp
      exact ⟨hvp, hpq_eq.symm.trans hvp⟩
  funext r
  by_cases hrp : r = p
  · subst hrp; exact hv_zero.1
  · by_cases hrq : r = q
    · subst hrq; exact hv_zero.2
    · exact hout r hrp hrq

/-- Axiom closure: when `2 * tau < ell` and `p ≠ q`, both `p` and `q` lie in `Cl_τ(A_{p,q})`. -/
lemma hallCl_axiom_contains_pair {ell tau : ℕ} (htau : 2 * tau < ell)
    {p q : Fin m} (hpq : p ≠ q) :
    p ∈ hallCl tau (bphpCollisionW (ell := ell) p q) ∧
      q ∈ hallCl tau (bphpCollisionW (ell := ell) p q) := by
  classical
  set W := bphpCollisionW (ell := ell) p q
  set C := hallCl tau W
  have hsub_pq : W ≤ blockSupportSubmodule ({p, q} : Finset (Fin m)) := by
    intro v hv r hr
    have hrp : r ≠ p := fun h => hr (by simp [h])
    have hrq : r ≠ q := fun h => hr (by simp [h])
    exact (mem_bphpCollisionW_props hpq hv).1 r hrp hrq
  have hdim_pq : dimInterVC W ({p, q} : Finset (Fin m)) = ell := by
    unfold dimInterVC
    rw [inf_eq_left.mpr hsub_pq]
    exact finrank_bphpCollisionW hpq
  have hcard_pq : ({p, q} : Finset (Fin m)).card = 2 := Finset.card_pair hpq
  have hscore_pos : 0 < hallScore W (tau : ℝ) ({p, q} : Finset (Fin m)) := by
    unfold hallScore
    rw [hdim_pq, hcard_pq]
    have hlt : ((2 * tau : ℕ) : ℝ) < (ell : ℝ) := by exact_mod_cast htau
    push_cast at hlt ⊢
    linarith
  have hscore_C : 0 < hallScore W (tau : ℝ) C :=
    lt_of_lt_of_le hscore_pos ((hallCl_spec tau W).1 {p, q})
  by_contra hnot
  have hbot : W ⊓ blockSupportSubmodule C = ⊥ := bphpCollisionW_inf_blockSupport_eq_bot hpq hnot
  have hdim0 : dimInterVC W C = 0 := by unfold dimInterVC; rw [hbot, finrank_bot]
  unfold hallScore at hscore_C
  rw [hdim0] at hscore_C
  have hnonneg : (0 : ℝ) ≤ (tau : ℝ) * (C.card : ℝ) := by positivity
  push_cast at hscore_C
  linarith

/-- **Core Collision-Count Bound:**
If `C = Cl_τ(H.W)`, `K.W ≤ H.W ⊔ V_C`, and `p ≠ q` with `¬(p ∈ C ∧ q ∈ C)`, then
`2 ^ (ell - 2 * tau) * |{y ∈ K | y p = y q}| ≤ |K|`. -/
lemma bphp_pair_collision_le {ell tau : ℕ} (H K : BphpAff ell m)
    (hKW : K.W ≤ H.W ⊔ blockSupportSubmodule (hallCl tau H.W))
    {p q : Fin m} (hpq : p ≠ q)
    (hnot : ¬ (p ∈ hallCl tau H.W ∧ q ∈ hallCl tau H.W)) :
    2 ^ (ell - 2 * tau) *
      ((bphpToAff K).points.filter
        (fun y => (bphpToVec.symm y) p = (bphpToVec.symm y) q)).card ≤
      (bphpToAff K).points.card := by
  classical
  set S_coll := (bphpToAff K).points.filter
    (fun y => (bphpToVec.symm y) p = (bphpToVec.symm y) q)
  by_cases hempty : S_coll = ∅
  · simp [hempty]
  · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let x₀ : BphpVec ell m := bphpToVec.symm y₀
    have hx₀K : K.mem x₀ := (bphpToAff_mem_iff K x₀).mp (by
      simpa [x₀] using (Finset.mem_filter.mp hy₀).1)
    have hx₀pq : x₀ p = x₀ q := (Finset.mem_filter.mp hy₀).2
    -- `S_coll = (bphpToAff K').points` for `K' = ⟨K.W ⊔ bphpCollisionW p q, x₀⟩`.
    let K' : BphpAff ell m := ⟨K.W ⊔ bphpCollisionW (ell := ell) p q, x₀⟩
    have hS_eq : S_coll = (bphpToAff K').points := by
      ext y
      let x := bphpToVec.symm y
      have hyx : y = bphpToVec x := (bphpToVec.apply_symm_apply y).symm
      rw [hyx]
      simp only [S_coll, Finset.mem_filter, bphpToAff_mem_iff, LinearEquiv.symm_apply_apply]
      unfold BphpAff.mem K'
      constructor
      · rintro ⟨hxK, hxpq⟩ a ha
        rcases Submodule.mem_sup.mp ha with ⟨w, hw, u, hu, rfl⟩
        rw [bphpDot_add_left, bphpDot_add_left, hxK w hw, hx₀K w hw]
        have hu1 : bphpDot u x = 0 := by
          have := (bphpAxiomAff_mem_iff p q x).mpr hxpq u hu
          simpa [bphpAxiomAff, bphpDot_comm u 0, bphpDot_zero_left] using this
        have hu2 : bphpDot u x₀ = 0 := by
          have := (bphpAxiomAff_mem_iff p q x₀).mpr hx₀pq u hu
          simpa [bphpAxiomAff, bphpDot_comm u 0, bphpDot_zero_left] using this
        rw [hu1, hu2]
      · intro h
        refine ⟨fun w hw => (h w (Submodule.mem_sup_left hw)).trans (hx₀K w hw), ?_⟩
        rw [← bphpAxiomAff_mem_iff p q x]
        intro u hu
        have hu0 := h u (Submodule.mem_sup_right hu)
        have hu2 : bphpDot u x₀ = 0 := by
          have := (bphpAxiomAff_mem_iff p q x₀).mpr hx₀pq u hu
          simpa [bphpAxiomAff, bphpDot_comm u 0, bphpDot_zero_left] using this
        change bphpDot u x = bphpDot u 0
        rw [bphpDot_comm u 0, bphpDot_zero_left]
        exact hu0.trans hu2
    -- Prove `finrank (K.W ⊓ bphpCollisionW p q) ≤ 2 * tau`.
    set C := hallCl tau H.W
    set C' := C ∪ ({p, q} : Finset (Fin m))
    have hinf_le : Module.finrank (ZMod 2) ↥(K.W ⊓ bphpCollisionW (ell := ell) p q) ≤ 2 * tau := by
      let D := K.W ⊓ bphpCollisionW (ell := ell) p q
      let VC := blockSupportSubmodule (ell := ell) C
      let VC' := blockSupportSubmodule (ell := ell) C'
      have hVC_le : VC ≤ VC' := fun v hv r hr => hv r (fun hC => hr (Finset.mem_union_left _ hC))
      have hcoll_le : bphpCollisionW (ell := ell) p q ≤ VC' := fun v hv r hr => by
        have hrp : r ≠ p := fun h => hr (Finset.mem_union_right _ (by simp [h]))
        have hrq : r ≠ q := fun h => hr (Finset.mem_union_right _ (by simp [h]))
        exact (mem_bphpCollisionW_props hpq hv).1 r hrp hrq
      have hD_le : D ≤ (H.W ⊓ VC') ⊔ VC := by
        intro v hv
        have hv1 : v ∈ H.W ⊔ VC := hKW hv.1
        have hv2 : v ∈ VC' := hcoll_le hv.2
        rcases Submodule.mem_sup.mp hv1 with ⟨h, hh, c, hc, rfl⟩
        refine Submodule.mem_sup.mpr ⟨h, ⟨hh, ?_⟩, c, hc, rfl⟩
        have hsub := Submodule.sub_mem VC' hv2 (hVC_le hc)
        simpa using hsub
      have hD_inf_VC : D ⊓ VC = ⊥ := by
        rw [eq_bot_iff]
        have hsub : D ⊓ VC ≤ bphpCollisionW (ell := ell) p q ⊓ VC :=
          inf_le_inf_right VC inf_le_right
        exact hsub.trans (le_of_eq (bphpCollisionW_inf_blockSupport_eq_bot hpq hnot))
      -- Compare `finrank (D ⊔ VC) ≤ finrank ((H.W ⊓ VC') ⊔ VC)`.
      have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq D VC
      rw [hD_inf_VC, finrank_bot, add_zero] at hmod1
      have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (H.W ⊓ VC') VC
      have hinf2 : (H.W ⊓ VC') ⊓ VC = H.W ⊓ VC := by
        rw [inf_assoc, inf_eq_right.mpr hVC_le]
      rw [hinf2] at hmod2
      have hsup_le : D ⊔ VC ≤ (H.W ⊓ VC') ⊔ VC := sup_le hD_le le_sup_right
      have hfin_le := Submodule.finrank_mono hsup_le
      have hdim_diff : Module.finrank (ZMod 2) D ≤ dimInterVC H.W C' - dimInterVC H.W C := by
        change Module.finrank (ZMod 2) D ≤
          Module.finrank (ZMod 2) ↥(H.W ⊓ VC') - Module.finrank (ZMod 2) ↥(H.W ⊓ VC)
        omega
      -- Use maximality of `C = hallCl tau H.W` on `C'`.
      have hopt := (hallCl_spec tau H.W).1 C'
      unfold hallScore at hopt
      have hcard_le : C'.card ≤ C.card + 2 := by
        calc C'.card ≤ C.card + ({p, q} : Finset (Fin m)).card :=
              Finset.card_union_le _ _
          _ = C.card + 2 := by rw [Finset.card_pair hpq]
      have hreal : (dimInterVC H.W C' : ℝ) - (dimInterVC H.W C : ℝ) ≤
          (tau : ℝ) * ((C'.card : ℝ) - (C.card : ℝ)) := by linarith
      have hreal2 : (dimInterVC H.W C' : ℝ) - (dimInterVC H.W C : ℝ) ≤ (2 * tau : ℕ) := by
        have hcle : (C'.card : ℝ) - (C.card : ℝ) ≤ 2 := by
          have : (C'.card : ℝ) ≤ (C.card : ℝ) + 2 := by exact_mod_cast hcard_le
          linarith
        have htau0 : (0 : ℝ) ≤ (tau : ℝ) := by positivity
        have hmul : (tau : ℝ) * ((C'.card : ℝ) - (C.card : ℝ)) ≤ (tau : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hcle htau0
        push_cast
        linarith
      have hnat_diff : dimInterVC H.W C' ≤ dimInterVC H.W C + 2 * tau := by
        have : (dimInterVC H.W C' : ℝ) ≤ ((dimInterVC H.W C + 2 * tau : ℕ) : ℝ) := by
          push_cast at hreal2 ⊢; linarith
        exact_mod_cast this
      change Module.finrank (ZMod 2) D ≤ 2 * tau
      omega
    -- Translate `finrank` bound to cardinality bound!
    rw [hS_eq, (bphpToAff K').card_points, (bphpToAff K).card_points,
      bphpToAff_codim, bphpToAff_codim, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq K.W (bphpCollisionW (ell := ell) p q)
    rw [finrank_bphpCollisionW hpq] at hmod
    have hcodK' : Module.finrank (ZMod 2) K'.W ≤ bphpDim ell m := by
      have h := (bphpToAff K').codim_le
      rwa [bphpToAff_codim] at h
    have hleK : Module.finrank (ZMod 2) K.W ≤ Module.finrank (ZMod 2) K'.W :=
      Submodule.finrank_mono le_sup_left
    change Module.finrank (ZMod 2) K'.W +
      Module.finrank (ZMod 2) ↥(K.W ⊓ bphpCollisionW (ell := ell) p q) =
      Module.finrank (ZMod 2) K.W + ell at hmod
    omega

/-! ### Part 3: Existence of Separating Linear Hash `A : Fin t → BphpHole ell →ₗ[ZMod 2] ZMod 2` -/

/-- **Linear-Hash Separation Lemma:**
If `x` is injective on `C` and `C.card * C.card < 2 ^ t`, then there exist `t` linear functionals
`A : Fin t → BphpHole ell` separating all distinct pairs `p ≠ q` in `C`. -/
lemma exists_separating_linear_hash {ell t : ℕ}
    (C : Finset (Fin m)) (x : BphpVec ell m)
    (hinj : Set.InjOn x (C : Set (Fin m)))
    (ht : C.card * C.card < 2 ^ t) :
    ∃ A : Fin t → BphpHole ell,
      ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∃ j : Fin t, vecDot (A j) (x p) ≠ vecDot (A j) (x q) := by
  classical
  let AllA : Finset (Fin t → BphpHole ell) := Finset.univ
  have hAllA : AllA.card = 2 ^ (t * ell) := by
    simp only [AllA, Finset.card_univ, Fintype.card_pi, BphpHole, ZMod.card, Finset.prod_const,
      Fintype.card_fin]
    rw [← pow_mul, mul_comm ell t]
  let Pairs : Finset (Fin m × Fin m) :=
    (C ×ˢ C).filter (fun pq => pq.1 ≠ pq.2)
  let Bad (pq : Fin m × Fin m) : Finset (Fin t → BphpHole ell) :=
    AllA.filter (fun A => ∀ j : Fin t, vecDot (A j) (x pq.1) = vecDot (A j) (x pq.2))
  -- For `p ≠ q` in `C`, `x p ≠ x q`, so `|{a : BphpHole ell | ⟨a, x p + x q⟩ = 0}| = 2^(ell-1)`.
  have hBad_card : ∀ pq ∈ Pairs, (Bad pq).card * 2 ^ t = 2 ^ (t * ell) := by
    intro ⟨p, q⟩ hpq
    have hpC : p ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have hqC : q ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
    have hne : p ≠ q := (Finset.mem_filter.mp hpq).2
    have hxne : x p ≠ x q := fun h => hne (hinj hpC hqC h)
    -- Pick a coordinate `b₀ : Fin ell` where `x p b₀ ≠ x q b₀`.
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ell, x p b₀ ≠ x q b₀ := by
      by_contra hall; push Not at hall; exact hxne (funext hall)
    -- Count `{a : BphpHole ell | vecDot a (x p) = vecDot a (x q)}` via involutive flip at `b₀`!
    let Good1 : Finset (BphpHole ell) :=
      Finset.univ.filter (fun a => vecDot a (x p) = vecDot a (x q))
    have hGood1 : 2 * Good1.card = 2 ^ ell := by
      let flip : BphpHole ell → BphpHole ell := fun a => a + Pi.single b₀ 1
      have hflip_invol : ∀ a, flip (flip a) = a := fun a => by
        simp only [flip, add_assoc, vec_add_self, add_zero]
      have hflip_dot : ∀ a, vecDot (flip a) (x p) = vecDot (flip a) (x q) ↔
          vecDot a (x p) ≠ vecDot a (x q) := by
        intro a
        have hsingle : ∀ u : BphpHole ell, vecDot (Pi.single b₀ 1) u = u b₀ := fun u => by
          unfold vecDot
          rw [Finset.sum_eq_single b₀]
          · simp
          · intro i _ hib; simp [hib]
          · intro h; exact absurd (Finset.mem_univ b₀) h
        simp only [flip, vecDot_add_left, hsingle]
        generalize vecDot a (x p) = u₁
        generalize vecDot a (x q) = u₂
        generalize x p b₀ = v₁ at hb₀ ⊢
        generalize x q b₀ = v₂ at hb₀ ⊢
        rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases u₂ with rfl | rfl <;>
          rcases zmod2_cases v₁ with rfl | rfl <;> rcases zmod2_cases v₂ with rfl | rfl <;>
          first | exact (by decide) | simp_all
      have hcompl : (Finset.univ \ Good1).card = Good1.card := by
        refine Finset.card_bij (fun a _ => flip a)
          (fun a ha => by
            have hnot : vecDot a (x p) ≠ vecDot a (x q) := by
              intro heq; exact (Finset.mem_sdiff.mp ha).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hflip_dot a).mpr hnot⟩)
          (fun a₁ _ a₂ _ h => by simpa [hflip_invol] using congrArg flip h)
          (fun a ha => ⟨flip a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
            ((hflip_dot a).mp (by simpa [hflip_invol] using (Finset.mem_filter.mp hmem).2))
              (Finset.mem_filter.mp ha).2⟩, hflip_invol a⟩)
      have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good1)
      rw [hcompl, Finset.card_univ] at htot
      have huniv : Fintype.card (BphpHole ell) = 2 ^ ell := by
        simp [BphpHole, Fintype.card_pi, ZMod.card]
      omega
    -- `Bad (p, q)` bijects with `Fin t → Good1`, so `(Bad (p, q)).card = Good1.card ^ t`.
    have hBad_eq : (Bad (p, q)).card = Good1.card ^ t := by
      have hbij : (Bad (p, q)).card = Fintype.card (Fin t → Good1) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun A hA j => ⟨A j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2 j⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun A₁ _ A₂ _ h => funext fun j => congrArg Subtype.val (congrFun h j))
          (fun f _ => ⟨fun j => (f j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun j => (Finset.mem_filter.mp (f j).2).2⟩, by funext j; rfl⟩)
      rw [hbij, Fintype.card_pi]
      simp [Fintype.card_coe]
    rw [hBad_eq, ← mul_pow, mul_comm Good1.card 2, hGood1, ← pow_mul, mul_comm ell t]
  -- Union bound: `(Pairs.biUnion Bad).card < AllA.card`.
  have hPairs_le : Pairs.card ≤ C.card * C.card := by
    calc Pairs.card ≤ (C ×ˢ C).card := Finset.card_filter_le _ _
      _ = C.card * C.card := Finset.card_product C C
  have hUnion_lt : (Pairs.biUnion Bad).card < AllA.card := by
    have h1 : (Pairs.biUnion Bad).card * 2 ^ t < AllA.card * 2 ^ t := by
      calc (Pairs.biUnion Bad).card * 2 ^ t
          ≤ (∑ pq ∈ Pairs, (Bad pq).card) * 2 ^ t :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ pq ∈ Pairs, (Bad pq).card * 2 ^ t := Finset.sum_mul _ _ _
        _ = ∑ _pq ∈ Pairs, 2 ^ (t * ell) := Finset.sum_congr rfl hBad_card
        _ = Pairs.card * 2 ^ (t * ell) := by simp
        _ ≤ (C.card * C.card) * 2 ^ (t * ell) := Nat.mul_le_mul_right _ hPairs_le
        _ < 2 ^ t * 2 ^ (t * ell) :=
            Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos _)
        _ = AllA.card * 2 ^ t := by rw [hAllA, mul_comm]
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨A, hA_not⟩ : ∃ A ∈ AllA, A ∉ Pairs.biUnion Bad := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show AllA ⊆ Pairs.biUnion Bad from hall)
    omega
  refine ⟨A, fun p hpC q hqC hpq => ?_⟩
  by_contra hall; push Not at hall
  exact hA_not.2 (Finset.mem_biUnion.mpr ⟨(p, q),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hqC⟩, hpq⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ A, hall⟩⟩)

/-! ### Part 4: Zero-Gap Truncation & Promotion Closure Forces `U* = univ` -/

/-- Exact `BPHP` parameters for `ell`. -/
def bphpW (ell : ℕ) : ℕ := ell * ell
def bphpTau (ell : ℕ) : ℕ := ell / 3
def bphpD (ell : ℕ) : ℕ := ell / 4
def bphpMaxC (ell : ℕ) : ℕ := bphpW ell / bphpTau ell
def bphpHashT (ell : ℕ) : ℕ := Nat.log 2 (bphpMaxC ell * bphpMaxC ell) + 1
def bphpDelta (ell : ℕ) : ℕ := bphpHashT ell * bphpMaxC ell
def bphpWProm (ell : ℕ) : ℕ := bphpW ell + bphpDelta ell

lemma bphpMaxC_pos {ell : ℕ} (hell : 240 ≤ ell) : 0 < bphpMaxC ell := by
  unfold bphpMaxC bphpW bphpTau
  have h1 : ell / 3 ≤ ell := Nat.div_le_self _ _
  have h2 : ell / 3 ≤ ell * ell := by nlinarith
  exact Nat.div_pos h2 (by omega)

lemma bphpMaxC_le {ell : ℕ} (hell : 240 ≤ ell) : bphpMaxC ell ≤ 4 * ell := by
  unfold bphpMaxC bphpW bphpTau
  have hle : ell * ell ≤ (ell / 3) * (4 * ell) := by
    have : ell ≤ 4 * (ell / 3) := by omega
    calc ell * ell ≤ ell * (4 * (ell / 3)) := Nat.mul_le_mul_left _ this
      _ = (ell / 3) * (4 * ell) := by ring
  exact Nat.div_le_of_le_mul hle

/-- Elementary exponential-vs-quadratic inequality for `ell ≥ 240`:
`bphpMaxC ell ^ 2 * 2 ^ bphpD ell ≤ 2 ^ (ell - 2 * bphpTau ell)`. -/
lemma bphp_collision_param_ok {ell : ℕ} (hell : 240 ≤ ell) :
    bphpMaxC ell * bphpMaxC ell * 2 ^ bphpD ell ≤ 2 ^ (ell - 2 * bphpTau ell) := by
  have hmaxC : bphpMaxC ell ≤ 4 * ell := bphpMaxC_le hell
  have hsq : bphpMaxC ell * bphpMaxC ell ≤ 16 * ell * ell := by
    calc bphpMaxC ell * bphpMaxC ell ≤ (4 * ell) * (4 * ell) := Nat.mul_le_mul hmaxC hmaxC
      _ = 16 * ell * ell := by ring
  -- Prove `16 * n * n ≤ 2 ^ (n / 12)` for all `n ≥ 240` by induction on `n`!
  have hexp : ∀ n : ℕ, 240 ≤ n → 16 * n * n ≤ 2 ^ (n / 12) := by
    intro n hn
    -- Induction on `m = n / 12 - 20`.
    have h12 : ∀ m : ℕ, 16 * (12 * (20 + m) + 11) * (12 * (20 + m) + 11) ≤ 2 ^ (20 + m) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have hstep : 16 * (12 * (20 + (m + 1)) + 11) * (12 * (20 + (m + 1)) + 11) ≤
            2 * (16 * (12 * (20 + m) + 11) * (12 * (20 + m) + 11)) := by nlinarith
        calc 16 * (12 * (20 + (m + 1)) + 11) * (12 * (20 + (m + 1)) + 11)
            ≤ 2 * (16 * (12 * (20 + m) + 11) * (12 * (20 + m) + 11)) := hstep
          _ ≤ 2 * 2 ^ (20 + m) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (20 + (m + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]
    have hm : 20 ≤ n / 12 := by omega
    have h1 := h12 (n / 12 - 20)
    have h20 : 20 + (n / 12 - 20) = n / 12 := by omega
    rw [h20] at h1
    have hnb : n ≤ 12 * (n / 12) + 11 := by omega
    calc 16 * n * n ≤ 16 * (12 * (n / 12) + 11) * (12 * (n / 12) + 11) := by nlinarith
      _ ≤ 2 ^ (n / 12) := h1
  have hsub : ell / 12 + bphpD ell ≤ ell - 2 * bphpTau ell := by
    unfold bphpD bphpTau; omega
  calc bphpMaxC ell * bphpMaxC ell * 2 ^ bphpD ell
      ≤ 16 * ell * ell * 2 ^ bphpD ell := Nat.mul_le_mul_right _ hsq
    _ ≤ 2 ^ (ell / 12) * 2 ^ bphpD ell := Nat.mul_le_mul_right _ (hexp ell hell)
    _ = 2 ^ (ell / 12 + bphpD ell) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (ell - 2 * bphpTau ell) := Nat.pow_le_pow_right (by norm_num) hsub

/-- Ambient dimension check: `bphpWProm ell + bphpD ell ≤ bphpDim ell m` for `ell ≥ 240`. -/
lemma bphp_ambient_dim_ok {ell m : ℕ} (hell : 240 ≤ ell) (hm : 2 ^ ell + 1 ≤ m) :
    bphpWProm ell + bphpD ell ≤ bphpDim ell m := by
  have hmaxC : bphpMaxC ell ≤ 4 * ell := bphpMaxC_le hell
  have hmaxC_pos : 0 < bphpMaxC ell := bphpMaxC_pos hell
  have ht_le : bphpHashT ell ≤ ell := by
    unfold bphpHashT
    have h1 : bphpMaxC ell * bphpMaxC ell < 2 ^ (ell - 1) := by
      have hcoll := bphp_collision_param_ok hell
      have hpos : 1 ≤ 2 ^ bphpD ell := Nat.one_le_two_pow
      have hlt : ell - 2 * bphpTau ell < ell - 1 := by unfold bphpTau; omega
      calc bphpMaxC ell * bphpMaxC ell
          ≤ bphpMaxC ell * bphpMaxC ell * 2 ^ bphpD ell := Nat.le_mul_of_pos_right _ hpos
        _ ≤ 2 ^ (ell - 2 * bphpTau ell) := hcoll
        _ < 2 ^ (ell - 1) := Nat.pow_lt_pow_right (by norm_num) hlt
    have hne0 : bphpMaxC ell * bphpMaxC ell ≠ 0 := by positivity
    have hlog : Nat.log 2 (bphpMaxC ell * bphpMaxC ell) < ell - 1 :=
      Nat.log_lt_of_lt_pow hne0 h1
    omega
  have hWprom : bphpWProm ell + bphpD ell ≤ 6 * ell * ell := by
    unfold bphpWProm bphpW bphpDelta bphpD
    have hmul : bphpHashT ell * bphpMaxC ell ≤ ell * (4 * ell) :=
      Nat.mul_le_mul ht_le hmaxC
    have hd : ell / 4 ≤ ell := Nat.div_le_self _ _
    nlinarith
  have h2ell : 6 * ell ≤ 2 ^ ell + 1 := by
    have hpow : ∀ n : ℕ, 10 ≤ n → 6 * n ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h10 : n < 10
        · have : n = 9 := by omega
          subst this; norm_num
        · have h1 := ih (by omega)
          rw [pow_succ]; omega
    have := hpow ell (by omega)
    omega
  unfold bphpDim
  calc bphpWProm ell + bphpD ell ≤ 6 * ell * ell := hWprom
    _ ≤ m * ell := Nat.mul_le_mul_right ell (h2ell.trans hm)

/-- **Pillar 4 Core Lemma (Zero-Gap Truncation Forces Full Promotion):**
Let `P : BphpDagResXor ell m` (`ell ≥ 240`). Let `highNodes` be the nodes `i : Fin P.size` with
`codim (P.nodes i) ≥ bphpW ell`, and `U₀ = ⋃_{i ∈ highNodes} (bphpToAff (P.nodes i)).points`.
Then `promClosure (bphpWProm ell) (bphpD ell) U₀ = Finset.univ`! -/
theorem bphp_truncation_forces_prom_univ {ell m : ℕ} (hell : 240 ≤ ell) (P : BphpDagResXor ell m) :
    let highNodes : Finset (Fin P.size) :=
      Finset.univ.filter (fun i => bphpW ell ≤ (bphpToAff (P.nodes i)).codim)
    let U₀ : Finset (Fin (bphpDim ell m) → ZMod 2) :=
      highNodes.biUnion (fun i => (bphpToAff (P.nodes i)).points)
    promClosure (bphpWProm ell) (bphpD ell) U₀ = Finset.univ := by
  classical
  intro highNodes U₀
  set W := bphpW ell
  set tau := bphpTau ell
  set d := bphpD ell
  set Wprom := bphpWProm ell
  set Ustar := promClosure Wprom d U₀
  by_contra hne
  -- Pick `y_root ∉ Ustar` to witness `ℱ (bphpRootAff ell m)`.
  obtain ⟨y_root, hy_root⟩ : ∃ y : Fin (bphpDim ell m) → ZMod 2, y ∉ Ustar := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  -- Define the `WEAK`-closed, `RES`-closed, axiom-free filter `ℱ`.
  let ℱ : BphpAff ell m → Prop := fun H =>
    (bphpToAff H).codim < W ∧
    ∃ x : BphpVec ell m, H.mem x ∧ bphpToVec x ∉ Ustar ∧
      Set.InjOn x (hallCl tau H.W : Set (Fin m))
  -- 1. Root `bphpRootAff ell m` satisfies `ℱ` (its Hall-closure is `∅`).
  have hroot : ℱ (bphpRootAff ell m) := by
    have hfin0 : Module.finrank (ZMod 2) (bphpRootAff ell m).W = 0 :=
      finrank_bot (ZMod 2) (BphpVec ell m)
    have hcod0 : (bphpToAff (bphpRootAff ell m)).codim = 0 := by
      rw [bphpToAff_codim, hfin0]
    have hWpos : 0 < W := by unfold W bphpW; nlinarith
    have hCl0 : hallCl tau (bphpRootAff ell m).W = ∅ := by
      have hmul := hallCl_card_mul_le tau (bphpRootAff ell m).W
      rw [hfin0] at hmul
      have htau_pos : 0 < tau := by unfold tau bphpTau; omega
      have hcard0 : (hallCl tau (bphpRootAff ell m).W).card = 0 := by nlinarith
      exact Finset.card_eq_zero.mp hcard0
    refine ⟨by omega, bphpToVec.symm y_root, bphpRootAff_mem _, by simpa using hy_root, ?_⟩
    rw [hCl0]; simp
  -- 2. Axioms `bphpAxiomAff p q` (`p ≠ q`) NEVER satisfy `ℱ`.
  have hax : ∀ p q, p ≠ q → ¬ ℱ (bphpAxiomAff (ell := ell) p q) := by
    intro p q hpq ⟨_, x, hxmem, _, hinj⟩
    have htau : 2 * tau < ell := by unfold tau bphpTau; omega
    obtain ⟨hp, hq⟩ := hallCl_axiom_contains_pair htau hpq
    have hxpq : x p = x q := (bphpAxiomAff_mem_iff p q x).mp hxmem
    exact hpq (hinj hp hq hxpq)
  -- 3. `WEAK`-closure (ZERO GAP!).
  have hweak : ∀ H₁ H₂ : BphpAff ell m, (∀ x, H₁.mem x → H₂.mem x) → ℱ H₁ → ℱ H₂ := by
    intro H₁ H₂ hsub ⟨hcod1, x, hx1, hxU, hinj1⟩
    have hWle : H₂.W ≤ H₁.W := bphpAff_subset_imp_W_le hsub
    have hcod2 : (bphpToAff H₂).codim < W := by
      rw [bphpToAff_codim] at hcod1 ⊢
      exact lt_of_le_of_lt (Submodule.finrank_mono hWle) hcod1
    have hCl_sub : hallCl tau H₂.W ⊆ hallCl tau H₁.W := hallCl_mono tau hWle
    exact ⟨hcod2, x, hsub x hx1, hxU, hinj1.mono (by exact_mod_cast hCl_sub)⟩
  -- Apply `exists_res_crossing` to get a `RES` crossing node `i`!
  obtain ⟨i, hi⟩ := exists_res_crossing P ℱ hroot hax hweak
  unfold IsResCrossing at hi
  cases hr : P.rule i with
  | axiom_step _ _ _ _ => rw [hr] at hi; exact hi
  | weak_step _ _ _ => rw [hr] at hi; exact hi
  | res_step u₁ u₂ _ _ a hW₁ hW₂ hcov =>
    rw [hr] at hi
    obtain ⟨⟨hcod_i, x, hxi, hxU, hinj_i⟩, hnot1, hnot2⟩ := hi
    set H := P.nodes i
    set C := hallCl tau H.W
    set W' := H.W ⊔ Submodule.span (ZMod 2) {a}
    set C' := hallCl tau W'
    -- Bound `C.card ≤ maxC` and `C'.card ≤ maxC`.
    have htau_pos : 0 < tau := by unfold tau bphpTau; omega
    have hC_le : C.card ≤ bphpMaxC ell := by
      have hmul : tau * C.card ≤ Module.finrank (ZMod 2) H.W := hallCl_card_mul_le tau H.W
      rw [bphpToAff_codim] at hcod_i
      exact Nat.le_div_iff_mul_le htau_pos |>.mpr (by rw [mul_comm]; omega)
    have hW'_fin : Module.finrank (ZMod 2) W' ≤ W := by
      rw [bphpToAff_codim] at hcod_i
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.W (Submodule.span (ZMod 2) {a})
      have hsp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a}) ≤ 1 := finrank_span_le_card _
        |> fun h => le_trans h (by simp)
      change Module.finrank (ZMod 2) ↥(H.W ⊔ Submodule.span (ZMod 2) {a}) ≤ W
      omega
    have hC'_le : C'.card ≤ bphpMaxC ell := by
      have hmul := hallCl_card_mul_le tau W'
      exact Nat.le_div_iff_mul_le htau_pos |>.mpr (by rw [mul_comm]; exact le_trans hmul hW'_fin)
    -- Pick separating linear hash `A : Fin (bphpHashT ell) → BphpHole ell` on `C`!
    have ht_ok : C.card * C.card < 2 ^ bphpHashT ell := by
      calc C.card * C.card ≤ bphpMaxC ell * bphpMaxC ell := Nat.mul_le_mul hC_le hC_le
        _ < 2 ^ bphpHashT ell := Nat.lt_pow_succ_log_self (by norm_num) _
    obtain ⟨A, hAsep⟩ := exists_separating_linear_hash C x hinj_i ht_ok
    -- Build the linear-hash affine subspace `K ⊆ H` anchored at `x`!
    -- `K.W = H.W ⊔ span { embed(p, A j) : p ∈ C, j : Fin t }`.
    let hashVec (p : Fin m) (j : Fin (bphpHashT ell)) : BphpVec ell m :=
      fun r b => if r = p then A j b else 0
    have hhash_dot : ∀ p j (y : BphpVec ell m),
        bphpDot (hashVec p j) y = vecDot (A j) (y p) := fun p j y => by
      unfold bphpDot vecDot hashVec
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; apply Finset.sum_eq_zero; intro b _; simp [hrp]
      · intro h; exact absurd (Finset.mem_univ p) h
    let hashSet : Finset (BphpVec ell m) :=
      (C ×ˢ (Finset.univ : Finset (Fin (bphpHashT ell)))).image (fun pj => hashVec pj.1 pj.2)
    let K : BphpAff ell m := ⟨H.W ⊔ Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell m)), x⟩
    have hK_Wle : K.W ≤ H.W ⊔ blockSupportSubmodule C := by
      refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨p, j⟩, hpj, rfl⟩
      have hpC : p ∈ C := (Finset.mem_product.mp hpj).1
      refine Submodule.mem_sup_right fun r hr => ?_
      have hrp : r ≠ p := fun h => hr (h ▸ hpC)
      funext b; simp [hashVec, hrp]
    have hK_cod : (bphpToAff K).codim ≤ Wprom := by
      rw [bphpToAff_codim]
      rw [bphpToAff_codim] at hcod_i
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.W
        (Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell m)))
      have hsp : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell m))) ≤ hashSet.card := by
        let hs : Set (BphpVec ell m) := ↑hashSet
        calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) hs)
            ≤ hs.toFinset.card := finrank_span_le_card hs
          _ = hashSet.card := by simp [hs]
      have hcard : hashSet.card ≤ bphpDelta ell := by
        calc hashSet.card ≤ (C ×ˢ (Finset.univ : Finset (Fin (bphpHashT ell)))).card :=
              Finset.card_image_le
          _ = C.card * bphpHashT ell := by simp
          _ ≤ bphpMaxC ell * bphpHashT ell := Nat.mul_le_mul_right _ hC_le
          _ = bphpDelta ell := mul_comm _ _
      unfold Wprom bphpWProm
      change Module.finrank (ZMod 2)
          ↥(H.W ⊔ Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell m))) ≤
        W + bphpDelta ell
      omega
    -- Since `x ∈ K \ Ustar` and `Ustar` is `IsPromClosed Wprom d`, `|K| < 2^d * |K \ Ustar|`!
    have hK_dense : (bphpToAff K).points.card < 2 ^ d * ((bphpToAff K).points \ Ustar).card := by
      by_contra hle; push Not at hle
      have hKsub : (bphpToAff K).points ⊆ Ustar :=
        promClosure_isPromClosed Wprom d U₀ (bphpToAff K) hK_cod hle
      exact hxU (hKsub ((bphpToAff_mem_iff K x).mpr K.x₀_mem))
    -- Every `y ∈ K` is ALREADY injective on `C` (by `A`), so collisions on `C'` only happen on
    -- pairs `p ≠ q` in `C'` with `¬(p ∈ C ∧ q ∈ C)`!
    let BadPairs : Finset (Fin m × Fin m) :=
      (C' ×ˢ C').filter (fun pq => pq.1 ≠ pq.2 ∧ ¬ (pq.1 ∈ C ∧ pq.2 ∈ C))
    let Coll (pq : Fin m × Fin m) :
        Finset (Fin (bphpDim ell m) → ZMod 2) :=
      (bphpToAff K).points.filter (fun y => (bphpToVec.symm y) pq.1 = (bphpToVec.symm y) pq.2)
    let BadK := BadPairs.biUnion Coll
    have hBadK_lt : BadK.card < ((bphpToAff K).points \ Ustar).card := by
      have hBadPairs_le : BadPairs.card ≤ bphpMaxC ell * bphpMaxC ell := by
        calc BadPairs.card ≤ (C' ×ˢ C').card := Finset.card_filter_le _ _
          _ = C'.card * C'.card := Finset.card_product C' C'
          _ ≤ bphpMaxC ell * bphpMaxC ell := Nat.mul_le_mul hC'_le hC'_le
      have h1 : 2 ^ (ell - 2 * tau) * BadK.card ≤
          (bphpMaxC ell * bphpMaxC ell) * (bphpToAff K).points.card := by
        calc 2 ^ (ell - 2 * tau) * BadK.card
            ≤ 2 ^ (ell - 2 * tau) * ∑ pq ∈ BadPairs, (Coll pq).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ pq ∈ BadPairs, 2 ^ (ell - 2 * tau) * (Coll pq).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _pq ∈ BadPairs, (bphpToAff K).points.card := by
              refine Finset.sum_le_sum fun pq hpq => ?_
              obtain ⟨hne, hnot⟩ := (Finset.mem_filter.mp hpq).2
              exact bphp_pair_collision_le H K hK_Wle hne hnot
          _ = BadPairs.card * (bphpToAff K).points.card := by simp
          _ ≤ (bphpMaxC ell * bphpMaxC ell) * (bphpToAff K).points.card :=
              Nat.mul_le_mul_right _ hBadPairs_le
      have hcoll_ok := bphp_collision_param_ok hell
      have h2 : 2 ^ (ell - 2 * tau) * (2 ^ d * BadK.card) <
          2 ^ (ell - 2 * tau) * (2 ^ d * ((bphpToAff K).points \ Ustar).card) := by
        calc 2 ^ (ell - 2 * tau) * (2 ^ d * BadK.card)
            = 2 ^ d * (2 ^ (ell - 2 * tau) * BadK.card) := by ring
          _ ≤ 2 ^ d * ((bphpMaxC ell * bphpMaxC ell) * (bphpToAff K).points.card) :=
              Nat.mul_le_mul_left _ h1
          _ = (bphpMaxC ell * bphpMaxC ell * 2 ^ d) * (bphpToAff K).points.card := by ring
          _ ≤ 2 ^ (ell - 2 * tau) * (bphpToAff K).points.card :=
              Nat.mul_le_mul_right _ hcoll_ok
          _ < 2 ^ (ell - 2 * tau) * (2 ^ d * ((bphpToAff K).points \ Ustar).card) :=
              Nat.mul_lt_mul_of_pos_left hK_dense (Nat.two_pow_pos _)
      have h3 := Nat.lt_of_mul_lt_mul_left h2
      exact Nat.lt_of_mul_lt_mul_left h3
    -- Pick `y_good ∈ (bphpToAff K).points \ Ustar` outside `BadK`!
    obtain ⟨y_good, hy_sdiff, hy_notBad⟩ :
        ∃ y ∈ (bphpToAff K).points \ Ustar, y ∉ BadK := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (bphpToAff K).points \ Ustar ⊆ BadK from hall)
      omega
    let z : BphpVec ell m := bphpToVec.symm y_good
    have hzK : K.mem z := (bphpToAff_mem_iff K z).mp (by
      simpa [z] using (Finset.mem_sdiff.mp hy_sdiff).1)
    have hzU : bphpToVec z ∉ Ustar := by
      simpa [z] using (Finset.mem_sdiff.mp hy_sdiff).2
    have hzH : H.mem z := fun w hw =>
      (hzK w (Submodule.mem_sup_left hw)).trans (hxi w hw)
    -- `z` is injective on `C'`!
    have hzinj : Set.InjOn z (C' : Set (Fin m)) := by
      intro p hp q hq hzpq
      by_contra hpq
      by_cases hboth : p ∈ C ∧ q ∈ C
      · obtain ⟨j, hj⟩ := hAsep p hboth.1 q hboth.2 hpq
        have hmem_p : hashVec p j ∈ K.W := Submodule.mem_sup_right (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(p, j), Finset.mem_product.mpr ⟨hboth.1, Finset.mem_univ j⟩, rfl⟩)))
        have hmem_q : hashVec q j ∈ K.W := Submodule.mem_sup_right (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(q, j), Finset.mem_product.mpr ⟨hboth.2, Finset.mem_univ j⟩, rfl⟩)))
        have hp_eq : vecDot (A j) (z p) = vecDot (A j) (x p) := by
          simpa [hhash_dot] using hzK (hashVec p j) hmem_p
        have hq_eq : vecDot (A j) (z q) = vecDot (A j) (x q) := by
          simpa [hhash_dot] using hzK (hashVec q j) hmem_q
        exact hj (hp_eq.symm.trans (by rw [hzpq, hq_eq]))
      · exact hy_notBad (Finset.mem_biUnion.mpr ⟨(p, q),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq, hboth⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy_sdiff).1, hzpq⟩⟩)
    -- Since `z ∈ H`, either `z ∈ P.nodes u₁` or `z ∈ P.nodes u₂`!
    -- Neither can have `codim ≥ W` (otherwise `bphpToVec z ∈ U₀ ⊆ Ustar`), so `ℱ` holds for one!
    rcases hcov z hzH with hz1 | hz2
    · have hcod1 : (bphpToAff (P.nodes u₁)).codim < W := by
        by_contra hge; push Not at hge
        have hu1_hi : u₁ ∈ highNodes := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hge⟩
        have hzU0 : bphpToVec z ∈ U₀ :=
          Finset.mem_biUnion.mpr ⟨u₁, hu1_hi, (bphpToAff_mem_iff _ z).mpr hz1⟩
        exact hzU (subset_promClosure Wprom d U₀ hzU0)
      exact hnot1 ⟨hcod1, z, hz1, hzU, by rwa [hW₁]⟩
    · have hcod2 : (bphpToAff (P.nodes u₂)).codim < W := by
        by_contra hge; push Not at hge
        have hu2_hi : u₂ ∈ highNodes := Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hge⟩
        have hzU0 : bphpToVec z ∈ U₀ :=
          Finset.mem_biUnion.mpr ⟨u₂, hu2_hi, (bphpToAff_mem_iff _ z).mpr hz2⟩
        exact hzU (subset_promClosure Wprom d U₀ hzU0)
      exact hnot2 ⟨hcod2, z, hz2, hzU, by rwa [hW₂]⟩

/-! ### Part 5: Main Theorems — Exact Binomial, Explicit `n^{Ω(log log n)}`, and Superpolynomial -/

/-- **Exact Binomial Size Lower Bound for Unrestricted General `DAG Res(⊕)`:**
For every `ℓ ≥ 240` and every `P : BphpDagResXor ℓ`:
  `∑ i ∈ Finset.range (bphpD ℓ), choose (bphpWProm ℓ + bphpD ℓ) i ≤`
  `  P.size * ∑ i ∈ Finset.range (bphpD ℓ), choose (bphpDelta ℓ + bphpD ℓ) i`. -/
theorem bphp_general_dag_res_xor_binom_lb {ell m : ℕ} (hell : 240 ≤ ell) (hm : 2 ^ ell + 1 ≤ m)
    (P : BphpDagResXor ell m) :
    (∑ i ∈ Finset.range (bphpD ell), Nat.choose (bphpWProm ell + bphpD ell) i) ≤
      P.size * (∑ i ∈ Finset.range (bphpD ell), Nat.choose (bphpDelta ell + bphpD ell) i) := by
  classical
  let highNodes : Finset (Fin P.size) :=
    Finset.univ.filter (fun i => bphpW ell ≤ (bphpToAff (P.nodes i)).codim)
  let K := highNodes.card
  let e : Fin K ≃ highNodes := (Fintype.equivFinOfCardEq (Fintype.card_coe highNodes)).symm
  let E : Fin K → AffSub (bphpDim ell m) := fun j => bphpToAff (P.nodes (e j).1)
  have hcod : ∀ j : Fin K, bphpW ell ≤ (E j).codim := fun j =>
    (Finset.mem_filter.mp (e j).2).2
  have hunion : (Finset.univ.biUnion fun j : Fin K => (E j).points) =
      highNodes.biUnion (fun i => (bphpToAff (P.nodes i)).points) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E]
    constructor
    · rintro ⟨j, hy⟩; exact ⟨(e j).1, (e j).2, hy⟩
    · rintro ⟨i, hi, hy⟩; exact ⟨e.symm ⟨i, hi⟩, by simpa using hy⟩
  have hfull : promClosure (bphpWProm ell) (bphpD ell)
      (Finset.univ.biUnion fun j : Fin K => (E j).points) = Finset.univ := by
    rw [hunion]
    exact bphp_truncation_forces_prom_univ hell P
  have hNpos : 0 < bphpDim ell m := by
    unfold bphpDim; exact Nat.mul_pos (lt_of_lt_of_le (Nat.succ_pos _) hm) (by omega)
  have hNWd : bphpWProm ell + bphpD ell ≤ bphpDim ell m := bphp_ambient_dim_ok hell hm
  have hrW : bphpW ell ≤ bphpWProm ell := Nat.le_add_right _ _
  have hsub := subspace_promotion_lower_bound hNpos hNWd hrW E hcod hfull
  have hsub_eq : bphpWProm ell - bphpW ell = bphpDelta ell := by
    unfold bphpWProm; omega
  rw [hsub_eq] at hsub
  have hKle : K ≤ P.size := by
    calc K ≤ (Finset.univ : Finset (Fin P.size)).card := Finset.card_filter_le _ _
      _ = P.size := by simp
  exact le_trans hsub (Nat.mul_le_mul_right _ hKle)

/-- Elementary 6-line binomial ratio lemma:
If `q * (B + m) ≤ A`, then `q ^ m * choose (B + m) m ≤ choose (A + m) m`. -/
lemma pow_mul_choose_le_choose {q A B m : ℕ} (h : q * (B + m) ≤ A) :
    q ^ m * Nat.choose (B + m) m ≤ Nat.choose (A + m) m := by
  have hdesc : q ^ m * (B + m).descFactorial m ≤ (A + m).descFactorial m := by
    have haux : ∀ k : ℕ, k ≤ m → q ^ k * (B + k).descFactorial k ≤ (A + k).descFactorial k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.succ_descFactorial_succ,
          Nat.succ_descFactorial_succ, pow_succ]
        have hstep : q * (B + k + 1) ≤ A + k + 1 := by
          calc q * (B + k + 1) ≤ q * (B + m) := Nat.mul_le_mul_left q (by omega)
            _ ≤ A := h
            _ ≤ A + k + 1 := by omega
        calc q ^ k * q * ((B + k + 1) * (B + k).descFactorial k)
            = (q * (B + k + 1)) * (q ^ k * (B + k).descFactorial k) := by ring
          _ ≤ (A + k + 1) * (A + k).descFactorial k :=
              Nat.mul_le_mul hstep (ih (by omega))
    exact haux m le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hmul : m.factorial * (q ^ m * Nat.choose (B + m) m) ≤
      m.factorial * Nat.choose (A + m) m := by
    calc m.factorial * (q ^ m * Nat.choose (B + m) m)
        = q ^ m * (m.factorial * Nat.choose (B + m) m) := by ring
      _ ≤ m.factorial * Nat.choose (A + m) m := hdesc
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos m)

/-- Monotonicity of binomial coefficients on the left half: `i ≤ j` and `2 * j ≤ n` implies
`choose n i ≤ choose n j`. -/
lemma choose_mono_left_half {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    Nat.choose n i ≤ Nat.choose n j := by
  suffices h : ∀ s : ℕ, i + s ≤ j → Nat.choose n i ≤ Nat.choose n (i + s) by
    have := h (j - i) (by omega)
    rwa [Nat.add_sub_of_le hij] at this
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have hprev := ih (by omega)
    have hstep : Nat.choose n (i + s) ≤ Nat.choose n (i + s + 1) := by
      have hmul := Nat.choose_succ_right_eq n (i + s)
      have hle : i + s + 1 ≤ n - (i + s) := by omega
      have h1 : (i + s + 1) * Nat.choose n (i + s) ≤ (i + s + 1) * Nat.choose n (i + s + 1) := by
        calc (i + s + 1) * Nat.choose n (i + s)
            ≤ (n - (i + s)) * Nat.choose n (i + s) := Nat.mul_le_mul_right _ hle
          _ = Nat.choose n (i + s) * (n - (i + s)) := mul_comm _ _
          _ = Nat.choose n (i + s + 1) * (i + s + 1) := hmul.symm
          _ = (i + s + 1) * Nat.choose n (i + s + 1) := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos _)
    exact le_trans hprev hstep

/-- **Explicit `n^{Ω(log log n)}` Lower Bound for Unrestricted General `DAG Res(⊕)`:**
For every `ℓ ≥ 240`, every `q : ℕ` with `q * (bphpDelta ℓ + bphpD ℓ) ≤ bphpWProm ℓ + 1`, and
every Unrestricted General `DAG Res(⊕)` refutation `P` of `BPHP(m → 2^ℓ)`:
  `q ^ (bphpD ℓ - 1) ≤ bphpD ℓ * P.size`. -/
theorem bphp_general_dag_res_xor_superpoly_explicit {ell m q : ℕ} (hell : 240 ≤ ell)
    (hm : 2 ^ ell + 1 ≤ m) (hq : q * (bphpDelta ell + bphpD ell) ≤ bphpWProm ell + 1)
    (P : BphpDagResXor ell m) :
    q ^ (bphpD ell - 1) ≤ bphpD ell * P.size := by
  have hbinom := bphp_general_dag_res_xor_binom_lb hell hm P
  set d := bphpD ell
  set Δ := bphpDelta ell
  set Wp := bphpWProm ell
  have hd_pos : 1 ≤ d := by unfold d bphpD; omega
  -- Lower bound LHS by its single `i = d - 1` term.
  have hlhs : Nat.choose (Wp + d) (d - 1) ≤ ∑ i ∈ Finset.range d, Nat.choose (Wp + d) i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  -- Upper bound RHS using `choose (Δ + d) i ≤ choose (Δ + d) (d - 1)` for `i < d` (since `d ≤ Δ`)!
  have hd_le_Δ : d ≤ Δ := by
    unfold d bphpD Δ bphpDelta bphpHashT bphpMaxC bphpW bphpTau
    have h3le : ell / 3 ≤ ell := Nat.div_le_self _ _
    have h4le : ell / 4 ≤ ell := Nat.div_le_self _ _
    have h2 : ell / 4 ≤ ell * ell / (ell / 3) := by
      have : ell / 4 * (ell / 3) ≤ ell * ell := Nat.mul_le_mul h4le h3le
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr this
    have h3 : 1 ≤ Nat.log 2 (ell * ell / (ell / 3) * (ell * ell / (ell / 3))) + 1 := by omega
    calc ell / 4 ≤ ell * ell / (ell / 3) := h2
      _ = 1 * (ell * ell / (ell / 3)) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  have hrhs : (∑ i ∈ Finset.range d, Nat.choose (Δ + d) i) ≤ d * Nat.choose (Δ + d) (d - 1) := by
    calc (∑ i ∈ Finset.range d, Nat.choose (Δ + d) i)
        ≤ ∑ _i ∈ Finset.range d, Nat.choose (Δ + d) (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact choose_mono_left_half (by omega) (by omega)
      _ = d * Nat.choose (Δ + d) (d - 1) := by simp
  have hratio : q ^ (d - 1) * Nat.choose (Δ + d) (d - 1) ≤ Nat.choose (Wp + d) (d - 1) := by
    have h1 : Δ + d = (Δ + 1) + (d - 1) := by omega
    have h2 : Wp + d = (Wp + 1) + (d - 1) := by omega
    rw [h1, h2]
    exact pow_mul_choose_le_choose (by rwa [← h1])
  have hcomb : q ^ (d - 1) * Nat.choose (Δ + d) (d - 1) ≤
      (d * P.size) * Nat.choose (Δ + d) (d - 1) := by
    calc q ^ (d - 1) * Nat.choose (Δ + d) (d - 1)
        ≤ Nat.choose (Wp + d) (d - 1) := hratio
      _ ≤ ∑ i ∈ Finset.range d, Nat.choose (Wp + d) i := hlhs
      _ ≤ P.size * ∑ i ∈ Finset.range d, Nat.choose (Δ + d) i := hbinom
      _ ≤ P.size * (d * Nat.choose (Δ + d) (d - 1)) := Nat.mul_le_mul_left _ hrhs
      _ = (d * P.size) * Nat.choose (Δ + d) (d - 1) := by ring
  have hpos : 0 < Nat.choose (Δ + d) (d - 1) := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hcomb hpos

/-- **MAIN THEOREM (Unconditional Superpolynomial Bound for Unrestricted General `DAG Res(⊕)`):**
For **every** constant polynomial degree `C : ℕ`, there exists `ℓ₀ : ℕ` such that for all `ℓ ≥ ℓ₀`
and **every** Unrestricted General `DAG Res(⊕)` refutation `P` of the bundled collision-axiom
encoding of `BPHP(m → 2^ℓ)` (arbitrary DAG sharing, arbitrary depth, arbitrary re-asking,
arbitrary `WEAK` steps):
  `(2 ^ ℓ) ^ C ≤ P.size`.
For the standard CNF encoding, see `bphp_cnf_dag_res_xor_superpoly`. -/
theorem bphp_general_dag_res_xor_superpoly (C : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell → ∀ m : ℕ, 2 ^ ell + 1 ≤ m → ∀ P : BphpDagResXor ell m,
      (2 ^ ell) ^ C ≤ P.size := by
  let q : ℕ := 2 ^ (4 * (C + 2))
  -- Choose `ell₀` large enough that `ell ≥ 240`, `q * (Δ + d) ≤ W`, and `d * 2^(C*ell) ≤ q^(d-1)`.
  let ell₀ : ℕ := max 240 (max (1024 * q * q) (32 * (C + 2)))
  refine ⟨ell₀, fun ell hell m hm P => ?_⟩
  have h240 : 240 ≤ ell := le_trans (le_max_left _ _) hell
  have hqbig : 1024 * q * q ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hell
  have hCbig : 32 * (C + 2) ≤ ell := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hell
  -- 1. Show `q * (bphpDelta ell + bphpD ell) ≤ bphpWProm ell + 1`.
  have hmaxC : bphpMaxC ell ≤ 4 * ell := bphpMaxC_le h240
  have hmaxC_pos : 0 < bphpMaxC ell := bphpMaxC_pos h240
  have hpow4 : ∀ m : ℕ, 16 ≤ m → m ^ 4 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h16 : m < 16
      · have : m = 15 := by omega
        subst this; norm_num
      · have h1 := ih (by omega)
        have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
          have h16m : 16 ≤ m := by omega
          nlinarith [sq_nonneg m, sq_nonneg (m * m)]
        calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := hstep
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
  have hq2 : 256 ≤ q := by
    have : 8 ≤ 4 * (C + 2) := by omega
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * (C + 2)) := Nat.pow_le_pow_right (by norm_num) this
  set m := ell / (8 * q) - 1
  have hqm : 64 * q + 1 ≤ m := by
    have hdiv : 128 * q ≤ ell / (8 * q) :=
      Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith)
    omega
  have hm16 : 16 ≤ m := by omega
  have hlog_lt : bphpHashT ell ≤ ell / (8 * q) := by
    unfold bphpHashT
    have hlt : bphpMaxC ell * bphpMaxC ell < 2 ^ m := by
      have hm_ge : ell ≤ 16 * q * m := by
        have h2 : ell < 8 * q * (ell / (8 * q) + 1) :=
          Nat.lt_mul_div_succ ell (show 0 < 8 * q by omega)
        have h3 : ell / (8 * q) + 1 ≤ 2 * m := by omega
        calc ell ≤ 8 * q * (ell / (8 * q) + 1) := le_of_lt h2
          _ ≤ 8 * q * (2 * m) := Nat.mul_le_mul_left _ h3
          _ = 16 * q * m := by ring
      have hsq : bphpMaxC ell * bphpMaxC ell ≤ 16 * ell * ell := by
        calc bphpMaxC ell * bphpMaxC ell ≤ (4 * ell) * (4 * ell) := Nat.mul_le_mul hmaxC hmaxC
          _ = 16 * ell * ell := by ring
      have hlt_m4 : 16 * ell * ell < m ^ 4 := by
        have h1 : 16 * ell * ell ≤ 16 * (16 * q * m) * (16 * q * m) := by nlinarith
        have h2 : 16 * (16 * q * m) * (16 * q * m) = (64 * q) * (64 * q) * (m * m) := by ring
        have h3 : (64 * q) * (64 * q) < m * m := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        have h4 : (64 * q) * (64 * q) * (m * m) < m * m * (m * m) :=
          Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        have h5 : m * m * (m * m) = m ^ 4 := by ring
        omega
      exact lt_of_le_of_lt hsq (lt_of_lt_of_le hlt_m4 (hpow4 m hm16))
    have hne0 : bphpMaxC ell * bphpMaxC ell ≠ 0 := by positivity
    have hlog := Nat.log_lt_of_lt_pow hne0 hlt
    omega
  -- 2. Apply `bphp_general_dag_res_xor_superpoly_explicit`.
  have hq_ok : q * (bphpDelta ell + bphpD ell) ≤ bphpWProm ell + 1 := by
    unfold bphpWProm bphpW bphpDelta bphpD
    have h1 : q * (bphpHashT ell * bphpMaxC ell) ≤ ell * ell / 2 := by
      have hmul : q * (bphpHashT ell * bphpMaxC ell) ≤ q * ((ell / (8 * q)) * (4 * ell)) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul hlog_lt hmaxC)
      have h2 : q * ((ell / (8 * q)) * (4 * ell)) * 2 ≤ ell * ell := by
        have h3 : (ell / (8 * q)) * (8 * q) ≤ ell := Nat.div_mul_le_self ell (8 * q)
        calc q * ((ell / (8 * q)) * (4 * ell)) * 2
            = ((ell / (8 * q)) * (8 * q)) * ell := by ring
          _ ≤ ell * ell := Nat.mul_le_mul_right ell h3
      omega
    have h2 : q * (ell / 4) ≤ ell * ell / 2 := by
      have h4le : ell / 4 ≤ ell := Nat.div_le_self _ _
      have hqle : 2 * q ≤ ell := by nlinarith
      have hmul2 : 2 * (q * (ell / 4)) ≤ ell * ell := by nlinarith
      omega
    rw [mul_add]
    omega
  have hexpl := bphp_general_dag_res_xor_superpoly_explicit h240 hm hq_ok P
  -- 3. Show `bphpD ell * (2 ^ ell) ^ C ≤ q ^ (bphpD ell - 1)`!
  have hd_pos : 0 < bphpD ell := by unfold bphpD; omega
  have hfin : bphpD ell * (2 ^ ell) ^ C ≤ q ^ (bphpD ell - 1) := by
    have hd_lt : bphpD ell ≤ 2 ^ ell := by
      have : bphpD ell ≤ ell := Nat.div_le_self _ _
      exact le_trans this (le_of_lt Nat.lt_two_pow_self)
    have hexp_le : ell + C * ell ≤ 4 * (C + 2) * (bphpD ell - 1) := by
      unfold bphpD
      have h4 : ell ≤ 4 * (ell / 4 - 1) + 7 := by omega
      have h5 : (C + 2) * ell ≤ (C + 2) * (4 * (ell / 4 - 1) + 7) := Nat.mul_le_mul_left _ h4
      have h6 : 7 * (C + 2) ≤ ell := by omega
      nlinarith
    calc bphpD ell * (2 ^ ell) ^ C
        ≤ 2 ^ ell * (2 ^ ell) ^ C := Nat.mul_le_mul_right _ hd_lt
      _ = 2 ^ (ell + C * ell) := by rw [← pow_mul, ← pow_add, mul_comm ell C]
      _ ≤ 2 ^ (4 * (C + 2) * (bphpD ell - 1)) := Nat.pow_le_pow_right (by norm_num) hexp_le
      _ = q ^ (bphpD ell - 1) := by rw [pow_mul]
  exact Nat.le_of_mul_le_mul_left (le_trans hfin hexpl) hd_pos

end DagResXorSuperpoly.Weak
