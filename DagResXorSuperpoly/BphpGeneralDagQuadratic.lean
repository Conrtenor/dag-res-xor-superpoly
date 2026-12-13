/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import DagResXorSuperpoly.BphpHallClosure
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Unconditional `Ω(n²)` Size Lower Bound for Unrestricted General `DAG Res(⊕)` on `BPHP`

Proves a completely **unconditional, gap-free `Ω(n²)` size lower bound** for **Unrestricted
General `DAG Res(⊕)`** (arbitrary DAG sharing, arbitrary depth, arbitrary re-asking, arbitrary
`WEAK` steps) refuting the **bundled collision-axiom encoding** of the Bit Pigeonhole Principle
`BPHP(n + 1 → n = 2^ℓ)` (axioms `A_{p, q} = {x | x p = x q}`, codim `ℓ`) for all `ℓ ≥ 24`:

  `274 * P.size ≥ 2^ℓ * (2^ℓ + 1)`

(See `BphpCnfTransfer.lean` for the exact factor-2 simulation transferring this bound to the
**standard CNF encoding** `A_{p, q, v} = {x | x p = v ∧ x q = v}`: `548 * P.size ≥ 2^ℓ * (2^ℓ + 1)`.)

using our **Point-Anchored Supermodular Hall-Closure Filter** `𝒰_x` (`x ∈ ℬ_n`):

  `𝒰_x(W, x₀) :↔ x ∈ H(W, x₀) ∧ InjOn x Cl_{ℓ/3}(W) ∧ |Cl_{ℓ/3}(W)| ≤ 17`

1. **Exact Model (`BphpDagResXor`):** Nodes are non-empty affine subspaces `H = (W, x₀)` derived
   from `BPHP` collision axioms `A_{p, q} = {x | x p = x q}` via unrestricted `WEAK` (`H_v ⊆ H_u`)
   and `RES` (`H_v ⊆ H_{u₁} ∪ H_{u₂}` with `W_{u₁} = W_{u₂} = W_v ⊔ span{a}`), ending at `(⊥, 0)`.
2. **Universal Upward-Closed Filter Lower Bound (`filter_size_lower_bound`):** For any family of
   upward-closed, axiom-free filters containing `(⊥, 0)`, `|ℬ_n| ≤ S · max_{RES} |crossers|`.
3. **Exact Surjection Counting (`two_mul_card_bphpSurj`, `card_bphpSurj_eq_pair`,
   `card_bphpSurj_restrict_le`):**
   - `2 * |ℬ_n| = (n + 1) * n * n!`
   - For every `p ≠ q`, `|{x ∈ ℬ_n | x p = x q}| = n!` (Way 2: `≤ 136 * n!`)
   - For every `C₁` of size `k` and fixed `y : C₁ → Hole`,
     `|{x ∈ ℬ_n | x|_{C₁} = y}| ≤ n * (n + 1 - k)!`
     (Way 1: `≤ n!` via `dimInterVC_add_span_le` and a pure-`ℕ` cubing argument).
4. **Main Theorem (`bphp_general_dag_res_xor_quadratic_lb`):**
   For every `ℓ ≥ 24` and every Unrestricted General `DAG Res(⊕)` refutation `P` of
   `BPHP(2^ℓ + 1 → 2^ℓ)`, `274 * P.size ≥ 2^ℓ * (2^ℓ + 1)`.
-/

namespace DagResXorSuperpoly

open scoped BigOperators

/-! ### Part 1: Ambient Space, Affine Subspaces, and Unrestricted General `DAG Res(⊕)` -/

/-- Ambient `𝔽₂`-vector space `(𝔽₂^ℓ)^{2^ℓ + 1}` for `BPHP(2^ℓ + 1 → 2^ℓ)`. -/
abbrev BphpVec (ell : ℕ) := Fin (2 ^ ell + 1) → Fin ell → ZMod 2

/-- Hole space `𝔽₂^ℓ` of cardinality `n = 2^ℓ`. -/
abbrev BphpHole (ell : ℕ) := Fin ell → ZMod 2

/-- Standard `𝔽₂` inner product on `BphpVec ell`. -/
def bphpDot {ell : ℕ} (a x : BphpVec ell) : ZMod 2 :=
  ∑ i : Fin (2 ^ ell + 1), ∑ b : Fin ell, a i b * x i b

lemma bphpDot_add_right {ell : ℕ} (a x y : BphpVec ell) :
    bphpDot a (x + y) = bphpDot a x + bphpDot a y := by
  simp only [bphpDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma bphpDot_add_left {ell : ℕ} (a b x : BphpVec ell) :
    bphpDot (a + b) x = bphpDot a x + bphpDot b x := by
  simp only [bphpDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma bphpDot_smul_left {ell : ℕ} (c : ZMod 2) (a x : BphpVec ell) :
    bphpDot (c • a) x = c * bphpDot a x := by
  simp only [bphpDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma bphpDot_zero_left {ell : ℕ} (x : BphpVec ell) : bphpDot 0 x = 0 := by
  simp [bphpDot]

lemma bphpDot_comm {ell : ℕ} (a x : BphpVec ell) : bphpDot a x = bphpDot x a := by
  unfold bphpDot
  congr 1; ext i; congr 1; ext b; exact mul_comm _ _

/-- Non-empty affine subspace `H = (W, x₀) = {x | ∀ a ∈ W, ⟨a, x⟩ = ⟨a, x₀⟩}`. -/
structure BphpAff (ell : ℕ) where
  W : Submodule (ZMod 2) (BphpVec ell)
  x₀ : BphpVec ell

/-- Membership predicate `x ∈ H`. -/
def BphpAff.mem {ell : ℕ} (H : BphpAff ell) (x : BphpVec ell) : Prop :=
  ∀ a ∈ H.W, bphpDot a x = bphpDot a H.x₀

lemma BphpAff.x₀_mem {ell : ℕ} (H : BphpAff ell) : H.mem H.x₀ :=
  fun _ _ => rfl

/-- Standard basis vector `e_{p, b}` in `BphpVec ell`. -/
def bphpBasisVec {ell : ℕ} (p : Fin (2 ^ ell + 1)) (b : Fin ell) : BphpVec ell :=
  fun i j => if i = p ∧ j = b then 1 else 0

lemma bphpDot_basisVec {ell : ℕ} (p : Fin (2 ^ ell + 1)) (b : Fin ell) (x : BphpVec ell) :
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
def bphpDotLinear {ell : ℕ} : BphpVec ell →ₗ[ZMod 2] Module.Dual (ZMod 2) (BphpVec ell) where
  toFun a :=
    { toFun := fun x => bphpDot a x
      map_add' := fun x y => bphpDot_add_right a x y
      map_smul' := fun c x => by
        rw [bphpDot_comm, bphpDot_smul_left, bphpDot_comm]; rfl }
  map_add' a b := LinearMap.ext (fun x => bphpDot_add_left a b x)
  map_smul' c a := LinearMap.ext (fun x => bphpDot_smul_left c a x)

lemma bphpDotLinear_bijective {ell : ℕ} :
    Function.Bijective (bphpDotLinear (ell := ell)) := by
  have hinj : Function.Injective (bphpDotLinear (ell := ell)) := by
    intro a₁ a₂ h
    funext p b
    have := LinearMap.congr_fun h (bphpBasisVec p b)
    change bphpDot a₁ (bphpBasisVec p b) = bphpDot a₂ (bphpBasisVec p b) at this
    rw [bphpDot_comm a₁, bphpDot_basisVec, bphpDot_comm a₂, bphpDot_basisVec] at this
    exact this
  have hsurj : Function.Surjective (bphpDotLinear (ell := ell)) := by
    intro f
    refine ⟨fun p b => f (bphpBasisVec p b), LinearMap.ext (fun x => ?_)⟩
    change bphpDot (fun p b => f (bphpBasisVec p b)) x = f x
    have hx : x = ∑ p : Fin (2 ^ ell + 1), ∑ b : Fin ell, x p b • bphpBasisVec p b := by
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
lemma bphpAff_subset_imp_W_le {ell : ℕ} {H₁ H₂ : BphpAff ell}
    (hsub : ∀ x, H₁.mem x → H₂.mem x) : H₂.W ≤ H₁.W := by
  intro a ha
  by_contra ha1
  -- Build a linear functional `f` vanishing on `H₁.W` with `f a = 1`.
  have hmk : H₁.W.mkQ a ≠ 0 := fun h0 => ha1 ((Submodule.Quotient.mk_eq_zero H₁.W).mp h0)
  let eSpan := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (BphpVec ell ⧸ H₁.W) (H₁.W.mkQ a) hmk
  let qf : Submodule.span (ZMod 2) {H₁.W.mkQ a} →ₗ[ZMod 2] ZMod 2 := eSpan.symm.toLinearMap
  obtain ⟨g, hg⟩ := qf.exists_extend
  let f : Module.Dual (ZMod 2) (BphpVec ell) := g.comp H₁.W.mkQ
  obtain ⟨d, hd⟩ := bphpDotLinear_bijective.2 f
  have hd_dot : ∀ u : BphpVec ell, bphpDot u d = f u := fun u => by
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

/-- The `BPHP` collision axiom `A_{p, q} = {x | x p = x q}` as a `BphpAff ell`. -/
def bphpCollisionW {ell : ℕ} (p q : Fin (2 ^ ell + 1)) : Submodule (ZMod 2) (BphpVec ell) :=
  Submodule.span (ZMod 2) (Set.range (fun b : Fin ell => bphpBasisVec p b + bphpBasisVec q b))

def bphpAxiomAff {ell : ℕ} (p q : Fin (2 ^ ell + 1)) : BphpAff ell :=
  ⟨bphpCollisionW p q, 0⟩

lemma bphpAxiomAff_mem_iff {ell : ℕ} (p q : Fin (2 ^ ell + 1)) (x : BphpVec ell) :
    (bphpAxiomAff p q).mem x ↔ x p = x q := by
  constructor
  · intro h
    funext b
    have hmem : bphpBasisVec p b + bphpBasisVec q b ∈ (bphpAxiomAff p q).W :=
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
def bphpRootAff (ell : ℕ) : BphpAff ell := ⟨⊥, 0⟩

lemma bphpRootAff_mem {ell : ℕ} (x : BphpVec ell) : (bphpRootAff ell).mem x := by
  intro a ha
  change a ∈ (⊥ : Submodule (ZMod 2) (BphpVec ell)) at ha
  simp only [Submodule.mem_bot] at ha
  subst ha
  simp [bphpDot_zero_left]

/-- Rule justifying node `i` in an **Unrestricted General `DAG Res(⊕)`** refutation of `BPHP`. -/
inductive BphpRule {ell : ℕ} (S : ℕ) (nodes : Fin S → BphpAff ell) (i : Fin S) : Type
  | axiom_step (p q : Fin (2 ^ ell + 1)) (hpq : p ≠ q)
      (heq : nodes i = bphpAxiomAff p q) : BphpRule S nodes i
  | weak_step (u : Fin S) (hu : u.val < i.val)
      (hsub : ∀ x, (nodes i).mem x → (nodes u).mem x) : BphpRule S nodes i
  | res_step (u₁ u₂ : Fin S) (hu₁ : u₁.val < i.val) (hu₂ : u₂.val < i.val)
      (a : BphpVec ell)
      (hW₁ : (nodes u₁).W = (nodes i).W ⊔ Submodule.span (ZMod 2) {a})
      (hW₂ : (nodes u₂).W = (nodes i).W ⊔ Submodule.span (ZMod 2) {a})
      (hcov : ∀ x, (nodes i).mem x → (nodes u₁).mem x ∨ (nodes u₂).mem x) :
      BphpRule S nodes i

/-- An **Unrestricted General `DAG Res(⊕)`** refutation of `BPHP(2^ℓ + 1 → 2^ℓ)` of size `S`. -/
structure BphpDagResXor (ell : ℕ) where
  size : ℕ
  nodes : Fin size → BphpAff ell
  rule : ∀ i : Fin size, BphpRule size nodes i
  root : Fin size
  is_root : nodes root = bphpRootAff ell

/-! ### Part 2: Universal Upward-Closed Filter Lower Bound -/

/-- Crossing predicate: `𝒰` crosses `RES` node `i` of `P`. -/
def IsResCrossing {ell : ℕ} (P : BphpDagResXor ell)
    (𝒰 : BphpAff ell → Prop) (i : Fin P.size) : Prop :=
  match P.rule i with
  | .res_step u₁ u₂ _ _ _ _ _ _ =>
      𝒰 (P.nodes i) ∧ ¬ 𝒰 (P.nodes u₁) ∧ ¬ 𝒰 (P.nodes u₂)
  | _ => False

/-- **Upward-Closed Filter Witness Lemma:** Every upward-closed, axiom-free filter `𝒰` containing
`(⊥, 0)` must be crossed at some `RES` node `i` of `P`. -/
theorem exists_res_crossing {ell : ℕ} (P : BphpDagResXor ell)
    (𝒰 : BphpAff ell → Prop)
    (hroot : 𝒰 (bphpRootAff ell))
    (hax : ∀ p q, p ≠ q → ¬ 𝒰 (bphpAxiomAff p q))
    (hweak : ∀ H₁ H₂ : BphpAff ell, (∀ x, H₁.mem x → H₂.mem x) → 𝒰 H₁ → 𝒰 H₂) :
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
noncomputable def bphpCrossers {ell : ℕ} {α : Type*} (P : BphpDagResXor ell) (B : Finset α)
    (𝒰 : α → BphpAff ell → Prop) (i : Fin P.size) : Finset α := by
  classical
  exact B.filter (fun x => IsResCrossing P (𝒰 x) i)

/-- **Universal Upward-Closed Filter Size Bound:**
If every `RES` node is crossed by at most `M` elements of a finite test set `B`,
then `B.card ≤ P.size * M`. -/
theorem filter_size_lower_bound {ell : ℕ} {α : Type*}
    (P : BphpDagResXor ell) (B : Finset α)
    (𝒰 : α → BphpAff ell → Prop)
    (hroot : ∀ x ∈ B, 𝒰 x (bphpRootAff ell))
    (hax : ∀ x ∈ B, ∀ p q, p ≠ q → ¬ 𝒰 x (bphpAxiomAff p q))
    (hweak : ∀ x ∈ B, ∀ H₁ H₂ : BphpAff ell,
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

/-! ### Part 3: Exact Surjection Counting on `ℬ_n` -/

/-- Test distribution `ℬ_n`: all surjective maps `x : Fin (2^ℓ + 1) → 𝔽₂^ℓ` (each has a unique
colliding pair `{p*, q*}`). -/
noncomputable def bphpSurj (ell : ℕ) : Finset (BphpVec ell) :=
  by classical exact Finset.univ.filter (fun x : BphpVec ell => Function.Surjective x)

lemma mem_bphpSurj {ell : ℕ} {x : BphpVec ell} :
    x ∈ bphpSurj ell ↔ Function.Surjective x := by
  classical
  simp [bphpSurj]

lemma card_bphpHole (ell : ℕ) : Fintype.card (BphpHole ell) = 2 ^ ell := by
  simp [BphpHole]

lemma card_equiv_eq_factorial {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card β).factorial := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  have hc : Fintype.card (α ≃ β) = Fintype.card (Equiv.Perm β) :=
    Fintype.card_congr (Equiv.equivCongr e (Equiv.refl β))
  rw [hc, Fintype.card_perm]

/-- For a surjective map `x : Fin (n+1) → Hole` (`|Hole| = n`), the colliding pair is unique:
if `p ≠ q` and `x p = x q`, then `x` is bijective from `Fin (n+1) \ {q}` onto `Hole`. -/
lemma bphpSurj_inj_erase {ell : ℕ} {x : BphpVec ell} (hx : Function.Surjective x)
    {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q) (hxy : x p = x q) :
    Function.Bijective (fun r : {r : Fin (2 ^ ell + 1) // r ≠ q} => x r.1) := by
  have hsurj : Function.Surjective (fun r : {r : Fin (2 ^ ell + 1) // r ≠ q} => x r.1) := by
    intro h
    obtain ⟨r, rfl⟩ := hx h
    by_cases hrq : r = q
    · subst hrq; exact ⟨⟨p, hpq⟩, hxy⟩
    · exact ⟨⟨r, hrq⟩, rfl⟩
  have hcard : Fintype.card {r : Fin (2 ^ ell + 1) // r ≠ q} = Fintype.card (BphpHole ell) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, card_bphpHole]
    omega
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- Uniqueness of the colliding pair for `x ∈ ℬ_n`. -/
lemma bphpSurj_unique_collision {ell : ℕ} {x : BphpVec ell} (hx : Function.Surjective x)
    {p q r s : Fin (2 ^ ell + 1)} (hpq : p ≠ q) (hxy : x p = x q)
    (hrs : r ≠ s) (hrx : x r = x s) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  have hinj := (bphpSurj_inj_erase hx hpq hxy).1
  by_cases hrq : r = q
  · subst hrq
    have hsq : s ≠ r := hrs.symm
    have heq : (⟨s, hsq⟩ : {t // t ≠ r}) = ⟨p, hpq⟩ := hinj (hrx.symm.trans hxy.symm)
    exact Or.inr ⟨rfl, congrArg Subtype.val heq⟩
  · by_cases hsq : s = q
    · subst hsq
      have heq : (⟨r, hrq⟩ : {t // t ≠ s}) = ⟨p, hpq⟩ := hinj (hrx.trans hxy.symm)
      exact Or.inl ⟨congrArg Subtype.val heq, rfl⟩
    · have heq : (⟨r, hrq⟩ : {t // t ≠ q}) = ⟨s, hsq⟩ := hinj hrx
      exact absurd (congrArg Subtype.val heq) hrs

/-- Exact cardinality of `{x ∈ ℬ_n | x p = x q}` for any `p ≠ q`: equals `(2^ℓ)!`. -/
theorem card_bphpSurj_eq_pair {ell : ℕ} {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q) :
    ((bphpSurj ell).filter (fun x => x p = x q)).card = (2 ^ ell).factorial := by
  classical
  let E := {r : Fin (2 ^ ell + 1) // r ≠ q} ≃ BphpHole ell
  have hcardE : Fintype.card E = (2 ^ ell).factorial := by
    have hc1 : Fintype.card {r : Fin (2 ^ ell + 1) // r ≠ q} = Fintype.card (BphpHole ell) := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, card_bphpHole]
      omega
    rw [card_equiv_eq_factorial hc1, card_bphpHole]
  rw [← hcardE, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (x : BphpVec ell) (hx : x ∈ (bphpSurj ell).filter (fun x => x p = x q)) =>
      Equiv.ofBijective (fun r : {r : Fin (2 ^ ell + 1) // r ≠ q} => x r.1)
        (bphpSurj_inj_erase (mem_bphpSurj.mp (Finset.mem_filter.mp hx).1) hpq
          (Finset.mem_filter.mp hx).2))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    funext r
    by_cases hrq : r = q
    · subst hrq
      rw [← h1, ← h2]
      exact Equiv.congr_fun heq ⟨p, hpq⟩
    · exact Equiv.congr_fun heq ⟨r, hrq⟩
  · intro π _
    let x : BphpVec ell := fun r => if h : r = q then π ⟨p, hpq⟩ else π ⟨r, h⟩
    have hx_pq : x p = x q := by simp [x, hpq]
    have hx_surj : Function.Surjective x := by
      intro h
      obtain ⟨⟨r, hrq⟩, hr⟩ := π.surjective h
      exact ⟨r, by simp [x, hrq, hr]⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_bphpSurj.mpr hx_surj, hx_pq⟩, ?_⟩
    ext ⟨r, hrq⟩
    simp [x, hrq]

/-- **Exact cardinality of `ℬ_n`:** `2 * |ℬ_n| = (2^ℓ + 1) * 2^ℓ * (2^ℓ)!`. -/
theorem two_mul_card_bphpSurj (ell : ℕ) :
    2 * (bphpSurj ell).card = (2 ^ ell + 1) * 2 ^ ell * (2 ^ ell).factorial := by
  classical
  let P : Finset (Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) :=
    Finset.univ.filter (fun pq => pq.1 ≠ pq.2)
  have hPcard : P.card = (2 ^ ell + 1) * 2 ^ ell := by
    let D : Finset (Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) :=
      Finset.univ.filter (fun pq => pq.1 = pq.2)
    have hcomp : P = Finset.univ \ D := by
      ext ⟨a, b⟩; simp [P, D]
    have hdiag : D.card = 2 ^ ell + 1 := by
      trans (Finset.univ : Finset (Fin (2 ^ ell + 1))).card
      · refine Finset.card_bij (fun (pq : Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) _ => pq.1)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext h (ha'.symm.trans (h.trans hb'))
        · intro a _
          exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, hdiag]
    have : (2 ^ ell + 1) * (2 ^ ell + 1) = (2 ^ ell + 1) * 2 ^ ell + (2 ^ ell + 1) := by ring
    omega
  -- Double-count `{(x, (p, q)) | x ∈ ℬ_n, p ≠ q, x p = x q}`!
  have hdouble :
      ∑ x ∈ bphpSurj ell, (P.filter (fun pq => x pq.1 = x pq.2)).card =
      ∑ pq ∈ P, ((bphpSurj ell).filter (fun x => x pq.1 = x pq.2)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  -- Left side: every `x ∈ ℬ_n` has EXACTLY 2 ordered colliding pairs `(p*, q*)` and `(q*, p*)`.
  have hlhs : ∀ x ∈ bphpSurj ell, (P.filter (fun pq => x pq.1 = x pq.2)).card = 2 := by
    intro x hx
    have hsurj := mem_bphpSurj.mp hx
    have hnotinj : ¬ Function.Injective x := by
      intro hinj
      have hle := Fintype.card_le_of_injective x hinj
      rw [Fintype.card_fin, card_bphpHole] at hle
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨p, q, hxy, hpq⟩ := hnotinj
    have hset : P.filter (fun pq => x pq.1 = x pq.2) = {(p, q), (q, p)} := by
      ext ⟨r, s⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hrs, hrx⟩
        exact bphpSurj_unique_collision hsurj hpq hxy hrs hrx
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hpq, hxy⟩
        · exact ⟨hpq.symm, hxy.symm⟩
    rw [hset, Finset.card_pair]
    intro heq
    exact hpq (congrArg Prod.fst heq)
  -- Right side: every `(p, q) ∈ P` has exactly `(2^ℓ)!` matching `x ∈ ℬ_n`.
  have hrhs : ∀ pq ∈ P, ((bphpSurj ell).filter (fun x => x pq.1 = x pq.2)).card =
      (2 ^ ell).factorial := fun pq hpq =>
    card_bphpSurj_eq_pair (Finset.mem_filter.mp hpq).2
  rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs] at hdouble
  simp only [Finset.sum_const, smul_eq_mul] at hdouble
  rw [mul_comm, hdouble, hPcard]

/-- Non-injective surjections on pigeon subset `C₁`. -/
noncomputable def bphpNonInj {ell : ℕ} (C₁ : Finset (Fin (2 ^ ell + 1))) :
    Finset (BphpVec ell) := by
  classical
  exact (bphpSurj ell).filter (fun x => ¬ Set.InjOn x (C₁ : Set (Fin (2 ^ ell + 1))))

/-- **Way 2 Bound:** For any pigeon set `C₁` with `|C₁| ≤ c`, at most `(c.choose 2) * (2^ℓ)!`
assignments in `ℬ_n` fail to be injective on `C₁`. -/
theorem card_bphpSurj_not_injOn_le {ell c : ℕ} (C₁ : Finset (Fin (2 ^ ell + 1)))
    (hc : C₁.card ≤ c) :
    (bphpNonInj C₁).card ≤ c.choose 2 * (2 ^ ell).factorial := by
  classical
  let pairs := C₁.powersetCard 2
  have hcov : bphpNonInj C₁ ⊆
      pairs.biUnion (fun s => (bphpSurj ell).filter
        (fun x => ∀ p ∈ s, ∀ q ∈ s, x p = x q)) := by
    intro x hx
    simp only [bphpNonInj, Finset.mem_filter] at hx
    rcases hx with ⟨hxB, hni⟩
    rw [Set.InjOn] at hni
    push Not at hni
    obtain ⟨p, hp, q, hq, hxy, hpq⟩ := hni
    refine Finset.mem_biUnion.mpr ⟨{p, q}, ?_, Finset.mem_filter.mpr ⟨hxB, ?_⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩,
        Finset.card_pair hpq⟩
    · intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact hxy
      · exact hxy.symm
      · rfl
  have heach : ∀ s ∈ pairs,
      ((bphpSurj ell).filter (fun x => ∀ p ∈ s, ∀ q ∈ s, x p = x q)).card ≤
        (2 ^ ell).factorial := by
    intro s hs
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have hle1 : ((bphpSurj ell).filter (fun x => ∀ a ∈ ({p, q} : Finset _),
        ∀ b ∈ ({p, q} : Finset _), x a = x b)).card ≤
        ((bphpSurj ell).filter (fun x => x p = x q)).card := by
      refine Finset.card_le_card (fun x hx => ?_)
      rcases Finset.mem_filter.mp hx with ⟨hxB, hall⟩
      exact Finset.mem_filter.mpr ⟨hxB, hall p (by simp) q (by simp)⟩
    exact hle1.trans (card_bphpSurj_eq_pair hpq).le
  have hstep1 : (bphpNonInj C₁).card ≤ C₁.card.choose 2 * (2 ^ ell).factorial := by
    have h1 := Finset.card_le_card hcov
    have h2 : (pairs.biUnion (fun s => (bphpSurj ell).filter
        (fun x => ∀ p ∈ s, ∀ q ∈ s, x p = x q))).card ≤
        ∑ s ∈ pairs, ((bphpSurj ell).filter
          (fun x => ∀ p ∈ s, ∀ q ∈ s, x p = x q)).card := Finset.card_biUnion_le
    have h3 : ∑ s ∈ pairs, ((bphpSurj ell).filter
          (fun x => ∀ p ∈ s, ∀ q ∈ s, x p = x q)).card ≤
        ∑ _s ∈ pairs, (2 ^ ell).factorial := Finset.sum_le_sum heach
    have h4 : ∑ _s ∈ pairs, (2 ^ ell).factorial = C₁.card.choose 2 * (2 ^ ell).factorial := by
      simp [pairs, Finset.card_powersetCard]
    omega
  exact hstep1.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hc))

/-- **Uniform Extension Bound on `ℬ_n` (all `k ≤ 2^ℓ + 1`):**
For any pigeon subset `C` of size `k` and any fixed partial assignment `y : C → 𝔽₂^ℓ`,
at most `2^ℓ * (2^ℓ + 1 - k)!` surjections `x ∈ ℬ_n` agree with `y` on `C`. -/
theorem card_bphpSurj_restrict_le {ell : ℕ} (C : Finset (Fin (2 ^ ell + 1)))
    (y : ↥C → BphpHole ell) :
    ((bphpSurj ell).filter (fun x => ∀ i : ↥C, x i.1 = y i)).card ≤
      2 ^ ell * (2 ^ ell + 1 - C.card).factorial := by
  classical
  let F := (bphpSurj ell).filter (fun x => ∀ i : ↥C, x i.1 = y i)
  change F.card ≤ 2 ^ ell * (2 ^ ell + 1 - C.card).factorial
  let U : Finset (Fin (2 ^ ell + 1)) := Finset.univ \ C
  have hUcard : U.card = 2 ^ ell + 1 - C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
  by_cases hyinj : Function.Injective y
  · -- Case 1: `y` is injective on `C`.
    let Yim : Finset (BphpHole ell) := Finset.univ.image y
    have hYim_card : Yim.card = C.card := by
      rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ, Fintype.card_coe]
    let Rem : Finset (BphpHole ell) := Finset.univ \ Yim
    have hRem_card : Rem.card = 2 ^ ell - C.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Yim), Finset.card_univ,
        card_bphpHole, hYim_card]
    by_cases hCbig : 2 ^ ell < C.card
    · have hle := Fintype.card_le_of_injective y hyinj
      rw [Fintype.card_coe, card_bphpHole] at hle
      omega
    push Not at hCbig
    have hex_u : ∀ x ∈ F, ∃ u ∈ U, ∃ h : BphpHole ell,
        x u = h ∧ (∀ r ∈ U.erase u, x r ∈ Rem) ∧
        Set.InjOn x ((U.erase u : Finset _) : Set _) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxy⟩
      have hsurj := mem_bphpSurj.mp hxB
      have hcov_rem : ∀ h ∈ Rem, ∃ r ∈ U, x r = h := by
        intro h hh
        obtain ⟨r, rfl⟩ := hsurj h
        refine ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun hrC => ?_⟩, rfl⟩
        have hmemY : x r ∈ Yim := by
          rw [hxy ⟨r, hrC⟩]
          exact Finset.mem_image.mpr ⟨⟨r, hrC⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.mp hh).2 hmemY
      choose f hfU hfx using hcov_rem
      let S : Finset (Fin (2 ^ ell + 1)) := Rem.attach.image (fun h => f h.1 h.2)
      have hSsub : S ⊆ U := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨h, _, rfl⟩
        exact hfU h.1 h.2
      have hScard : S.card = Rem.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab
          have hfa : f a.1 a.2 = f b.1 b.2 := hab
          have : a.1 = b.1 := by rw [← hfx a.1 a.2, ← hfx b.1 b.2, hfa]
          exact Subtype.ext this
      have hdiff_card : (U \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSsub, hUcard, hScard, hRem_card]
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have huU : u ∈ U := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
      have hS_eq : U.erase u = S := by
        ext r
        constructor
        · intro hr
          have hrU := (Finset.mem_erase.mp hr).2
          have hru := (Finset.mem_erase.mp hr).1
          by_contra hrS
          have : r ∈ U \ S := Finset.mem_sdiff.mpr ⟨hrU, hrS⟩
          rw [hu_eq, Finset.mem_singleton] at this
          exact hru this
        · intro hrS
          refine Finset.mem_erase.mpr ⟨?_, hSsub hrS⟩
          intro hru
          have huS : u ∈ S := hru ▸ hrS
          have : u ∈ U \ S := hu_eq ▸ Finset.mem_singleton_self u
          exact (Finset.mem_sdiff.mp this).2 huS
      refine ⟨u, huU, x u, rfl, ?_, ?_⟩
      · intro r hr
        rw [hS_eq] at hr
        rcases Finset.mem_image.mp hr with ⟨h, _, rfl⟩
        rw [hfx h.1 h.2]
        exact h.2
      · intro r₁ hr₁ r₂ hr₂ hreq
        rw [Finset.mem_coe, hS_eq] at hr₁ hr₂
        rcases Finset.mem_image.mp hr₁ with ⟨h₁, _, rfl⟩
        rcases Finset.mem_image.mp hr₂ with ⟨h₂, _, rfl⟩
        rw [hfx h₁.1 h₁.2, hfx h₂.1 h₂.2] at hreq
        have : h₁ = h₂ := Subtype.ext hreq
        rw [this]
    have hFsub : F ⊆ (U ×ˢ (Finset.univ : Finset (BphpHole ell))).biUnion (fun uh =>
        F.filter (fun x => x uh.1 = uh.2 ∧ (∀ r ∈ U.erase uh.1, x r ∈ Rem) ∧
          Set.InjOn x ((U.erase uh.1 : Finset _) : Set _))) := by
      intro x hx
      obtain ⟨u, huU, h, hxu, hrem, hinj⟩ := hex_u x hx
      exact Finset.mem_biUnion.mpr ⟨(u, h), Finset.mem_product.mpr ⟨huU, Finset.mem_univ h⟩,
        Finset.mem_filter.mpr ⟨hx, hxu, hrem, hinj⟩⟩
    have heach : ∀ uh ∈ U ×ˢ (Finset.univ : Finset (BphpHole ell)),
        (F.filter (fun x => x uh.1 = uh.2 ∧ (∀ r ∈ U.erase uh.1, x r ∈ Rem) ∧
          Set.InjOn x ((U.erase uh.1 : Finset _) : Set _))).card ≤
          (2 ^ ell - C.card).factorial := by
      intro ⟨u, h⟩ huh
      have huU : u ∈ U := (Finset.mem_product.mp huh).1
      let E := ↥(U.erase u) ≃ ↥Rem
      have hcard_er : Fintype.card ↥(U.erase u) = 2 ^ ell - C.card := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem huU, hUcard]; omega
      have hcard_rem : Fintype.card ↥Rem = 2 ^ ell - C.card := by
        rw [Fintype.card_coe, hRem_card]
      have hcardE : Fintype.card E = (2 ^ ell - C.card).factorial := by
        rw [card_equiv_eq_factorial (hcard_er.trans hcard_rem.symm), hcard_rem]
      rw [← hcardE, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun x => if hx : (∀ r ∈ U.erase u, x r ∈ Rem) ∧
            Set.InjOn x ((U.erase u : Finset _) : Set _) then
          Equiv.ofBijective (fun r : ↥(U.erase u) => ⟨x r.1, hx.1 r.1 r.2⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun r₁ r₂ heq => Subtype.ext (hx.2 r₁.2 r₂.2 (congrArg Subtype.val heq)),
               hcard_er.trans hcard_rem.symm⟩)
        else Fintype.equivOfCardEq (hcard_er.trans hcard_rem.symm))
        (fun _ _ => Finset.mem_univ _) ?_
      intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_filter.mp hx₁ with ⟨hx₁F, h1u, h1rem, h1inj⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨hx₂F, h2u, h2rem, h2inj⟩
      dsimp only at heq
      split_ifs at heq with h1ok h2ok
      · funext r
        by_cases hrC : r ∈ C
        · rw [(Finset.mem_filter.mp hx₁F).2 ⟨r, hrC⟩, (Finset.mem_filter.mp hx₂F).2 ⟨r, hrC⟩]
        · by_cases hru : r = u
          · subst hru; exact h1u.trans h2u.symm
          · have hrEr : r ∈ U.erase u :=
              Finset.mem_erase.mpr ⟨hru, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrC⟩⟩
            exact congrArg Subtype.val (Equiv.congr_fun heq ⟨r, hrEr⟩)
      · exact absurd ⟨h2rem, h2inj⟩ h2ok
      · exact absurd ⟨h1rem, h1inj⟩ h1ok
      · exact absurd ⟨h1rem, h1inj⟩ h1ok
    calc F.card
        ≤ ((U ×ˢ (Finset.univ : Finset (BphpHole ell))).biUnion (fun uh =>
            F.filter (fun x => x uh.1 = uh.2 ∧ (∀ r ∈ U.erase uh.1, x r ∈ Rem) ∧
              Set.InjOn x ((U.erase uh.1 : Finset _) : Set _)))).card :=
          Finset.card_le_card hFsub
      _ ≤ ∑ uh ∈ U ×ˢ (Finset.univ : Finset (BphpHole ell)),
            (F.filter (fun x => x uh.1 = uh.2 ∧ (∀ r ∈ U.erase uh.1, x r ∈ Rem) ∧
              Set.InjOn x ((U.erase uh.1 : Finset _) : Set _))).card := Finset.card_biUnion_le
      _ ≤ ∑ _uh ∈ U ×ˢ (Finset.univ : Finset (BphpHole ell)), (2 ^ ell - C.card).factorial :=
          Finset.sum_le_sum heach
      _ = U.card * 2 ^ ell * (2 ^ ell - C.card).factorial := by
          simp [Finset.card_product]
      _ = 2 ^ ell * ((2 ^ ell - C.card + 1) * (2 ^ ell - C.card).factorial) := by
          rw [hUcard]; have : 2 ^ ell + 1 - C.card = 2 ^ ell - C.card + 1 := by omega
          rw [this]; ring
      _ = 2 ^ ell * (2 ^ ell + 1 - C.card).factorial := by
          have : 2 ^ ell + 1 - C.card = 2 ^ ell - C.card + 1 := by omega
          rw [this, Nat.factorial_succ]
  · -- Case 2: `y` already has a collision inside `C` (`p ≠ q ∈ C`, `y p = y q`).
    rw [Function.Injective] at hyinj
    push Not at hyinj
    obtain ⟨⟨p, hpC⟩, ⟨q, hqC⟩, hypq, hpq_sub⟩ := hyinj
    have hpq : p ≠ q := fun h => hpq_sub (Subtype.ext h)
    let Yim : Finset (BphpHole ell) := Finset.univ.image y
    let Rem : Finset (BphpHole ell) := Finset.univ \ Yim
    by_cases hcard_eq : U.card = Rem.card
    · let E := ↥U ≃ ↥Rem
      have hcard_UR : Fintype.card ↥U = Fintype.card ↥Rem := by
        rw [Fintype.card_coe, Fintype.card_coe, hcard_eq]
      have hcardE : Fintype.card E = U.card.factorial := by
        rw [card_equiv_eq_factorial hcard_UR, Fintype.card_coe, ← hcard_eq]
      have hleU : F.card ≤ U.card.factorial := by
        rw [← hcardE, ← Finset.card_univ]
        have hmem_rem : ∀ x ∈ F, ∀ r : ↥U, x r.1 ∈ Rem := by
          intro x hx r
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxy⟩
          have hinj := (bphpSurj_inj_erase (mem_bphpSurj.mp hxB) hpq
            (by rw [hxy ⟨p, hpC⟩, hxy ⟨q, hqC⟩]; exact hypq)).1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmemY => ?_⟩
          rcases Finset.mem_image.mp hmemY with ⟨⟨c, hcC⟩, _, hce⟩
          have hrq : r.1 ≠ q := fun h => (Finset.mem_sdiff.mp r.2).2 (h ▸ hqC)
          by_cases hcq : c = q
          · subst hcq
            have h1 : x r.1 = x p := by
              rw [hxy ⟨p, hpC⟩, hypq, ← hce]
            have : (⟨r.1, hrq⟩ : {t // t ≠ c}) = ⟨p, hpq⟩ := hinj h1
            exact (Finset.mem_sdiff.mp r.2).2 ((congrArg Subtype.val this) ▸ hpC)
          · have h1 : x r.1 = x c := by rw [← hce, hxy ⟨c, hcC⟩]
            have : (⟨r.1, hrq⟩ : {t // t ≠ q}) = ⟨c, hcq⟩ := hinj h1
            exact (Finset.mem_sdiff.mp r.2).2 ((congrArg Subtype.val this) ▸ hcC)
        have hinj_U : ∀ x ∈ F, Function.Injective (fun r : ↥U => x r.1) := by
          intro x hx r₁ r₂ heq
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxy⟩
          have hinj := (bphpSurj_inj_erase (mem_bphpSurj.mp hxB) hpq
            (by rw [hxy ⟨p, hpC⟩, hxy ⟨q, hqC⟩]; exact hypq)).1
          have hr₁q : r₁.1 ≠ q := fun h => (Finset.mem_sdiff.mp r₁.2).2 (h ▸ hqC)
          have hr₂q : r₂.1 ≠ q := fun h => (Finset.mem_sdiff.mp r₂.2).2 (h ▸ hqC)
          have hsub_eq : (⟨r₁.1, hr₁q⟩ : {t // t ≠ q}) = ⟨r₂.1, hr₂q⟩ := hinj heq
          have hval_eq : r₁.1 = r₂.1 := congrArg (fun z : {t // t ≠ q} => z.1) hsub_eq
          exact Subtype.ext hval_eq
        refine Finset.card_le_card_of_injOn
          (fun x => if hx : x ∈ F then
            Equiv.ofBijective (fun r : ↥U => ⟨x r.1, hmem_rem x hx r⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun r₁ r₂ heq => hinj_U x hx (congrArg Subtype.val heq), hcard_UR⟩)
          else Fintype.equivOfCardEq hcard_UR)
          (fun _ _ => Finset.mem_univ _) ?_
        intro x₁ hx₁ x₂ hx₂ heq
        have h1' : x₁ ∈ F := hx₁
        have h2' : x₂ ∈ F := hx₂
        simp only [h1', h2', ↓reduceDIte] at heq
        funext r
        by_cases hrC : r ∈ C
        · rw [(Finset.mem_filter.mp h1').2 ⟨r, hrC⟩, (Finset.mem_filter.mp h2').2 ⟨r, hrC⟩]
        · have hrU : r ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrC⟩
          have hval := congrArg Subtype.val (Equiv.congr_fun heq ⟨r, hrU⟩)
          exact hval
      calc F.card ≤ U.card.factorial := hleU
        _ = 1 * (2 ^ ell + 1 - C.card).factorial := by rw [one_mul, hUcard]
        _ ≤ 2 ^ ell * (2 ^ ell + 1 - C.card).factorial :=
            Nat.mul_le_mul_right _ Nat.one_le_two_pow
    · have hFempty : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxB, hxy⟩
        have hbij := bphpSurj_inj_erase (mem_bphpSurj.mp hxB) hpq
          (by rw [hxy ⟨p, hpC⟩, hxy ⟨q, hqC⟩]; exact hypq)
        have him : U.image x = Rem := by
          ext h
          constructor
          · intro hh
            rcases Finset.mem_image.mp hh with ⟨r, hrU, rfl⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmemY => ?_⟩
            rcases Finset.mem_image.mp hmemY with ⟨⟨c, hcC⟩, _, hce⟩
            have hrq : r ≠ q := fun h => (Finset.mem_sdiff.mp hrU).2 (h ▸ hqC)
            by_cases hcq : c = q
            · subst hcq
              have h1 : x r = x p := by rw [hxy ⟨p, hpC⟩, hypq, ← hce]
              have hrp : r = p := congrArg Subtype.val (hbij.1 (a₁ := ⟨r, hrq⟩) (a₂ := ⟨p, hpq⟩) h1)
              exact (Finset.mem_sdiff.mp hrU).2 (hrp ▸ hpC)
            · have h1 : x r = x c := by rw [← hce, hxy ⟨c, hcC⟩]
              have hrc : r = c := congrArg Subtype.val (hbij.1 (a₁ := ⟨r, hrq⟩) (a₂ := ⟨c, hcq⟩) h1)
              exact (Finset.mem_sdiff.mp hrU).2 (hrc ▸ hcC)
          · intro hh
            obtain ⟨r, rfl⟩ := (mem_bphpSurj.mp hxB) h
            refine Finset.mem_image.mpr
              ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun hrC => ?_⟩, rfl⟩
            have hmemY : x r ∈ Yim := by
              rw [hxy ⟨r, hrC⟩]
              exact Finset.mem_image.mpr ⟨⟨r, hrC⟩, Finset.mem_univ _, rfl⟩
            exact (Finset.mem_sdiff.mp hh).2 hmemY
        have hinj_U : Set.InjOn x (U : Set _) := fun r₁ hr₁ r₂ hr₂ heq => by
          have hr₁q : r₁ ≠ q := fun h => (Finset.mem_sdiff.mp hr₁).2 (h ▸ hqC)
          have hr₂q : r₂ ≠ q := fun h => (Finset.mem_sdiff.mp hr₂).2 (h ▸ hqC)
          exact congrArg Subtype.val (hbij.1 (a₁ := ⟨r₁, hr₁q⟩) (a₂ := ⟨r₂, hr₂q⟩) heq)
        have : U.card = Rem.card := by rw [← him, Finset.card_image_of_injOn hinj_U]
        exact hcard_eq this
      rw [hFempty, Finset.card_empty]
      exact Nat.zero_le _

/-! ### Part 4: Way 1 Subspace Projection Count & Pure-`ℕ` Factorial Bound -/

/-- Set of partial assignments `y : C → 𝔽₂^ℓ` satisfying all equations of `H.W ∩ V_C`. -/
noncomputable def bphpRestrictAff {ell : ℕ} (H : BphpAff ell)
    (C : Finset (Fin (2 ^ ell + 1))) : Finset (↥C → BphpHole ell) := by
  classical
  exact Finset.univ.filter (fun y : ↥C → BphpHole ell =>
    ∀ u ∈ H.W ⊓ blockSupportSubmodule C,
      (∑ i : ↥C, ∑ b : Fin ell, u i.1 b * y i b) = bphpDot u H.x₀)

/-- Exact number of partial assignments `y : C → 𝔽₂^ℓ` satisfying all equations of `W ∩ V_C`:
equals `2^{|C| · ℓ - dim(W ∩ V_C)}`. -/
theorem card_restrict_aff_eq {ell : ℕ} (H : BphpAff ell) (C : Finset (Fin (2 ^ ell + 1))) :
    (bphpRestrictAff H C).card = 2 ^ (C.card * ell - dimInterVC H.W C) := by
  classical
  let U := H.W ⊓ blockSupportSubmodule C
  let T : (↥C → BphpHole ell) →ₗ[ZMod 2] Module.Dual (ZMod 2) ↥U :=
    { toFun := fun y =>
        { toFun := fun u => ∑ i : ↥C, ∑ b : Fin ell, u.1 i.1 b * y i b
          map_add' := fun u₁ u₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_assoc, Finset.mul_sum] }
      map_add' := fun y₁ y₂ => LinearMap.ext (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib])
      map_smul' := fun c y => LinearMap.ext (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, ← mul_assoc]
        rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext b; ring) }
  let y₀ : ↥C → BphpHole ell := fun i => H.x₀ i.1
  have hT_y0 : ∀ u : ↥U, T y₀ u = bphpDot u.1 H.x₀ := by
    intro u
    change (∑ i : ↥C, ∑ b : Fin ell, u.1 i.1 b * H.x₀ i.1 b) =
      ∑ i : Fin (2 ^ ell + 1), ∑ b : Fin ell, u.1 i b * H.x₀ i b
    rw [Finset.sum_coe_sort C (fun i => ∑ b : Fin ell, u.1 i b * H.x₀ i b)]
    refine Finset.sum_subset (Finset.subset_univ C) (fun i _ hiC => ?_)
    apply Finset.sum_eq_zero; intro b _
    rw [u.2.2 i hiC, Pi.zero_apply, zero_mul]
  have hcard_ker : (bphpRestrictAff H C).card = Fintype.card (LinearMap.ker T) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun y hy => ⟨y + y₀, by
        rw [LinearMap.mem_ker]
        refine LinearMap.ext (fun u => ?_)
        rw [map_add, LinearMap.add_apply, LinearMap.zero_apply, hT_y0 u]
        have h1 : T y u = bphpDot u.1 H.x₀ := by
          have hy' := (Finset.mem_filter.mp hy).2 u.1 u.2
          exact hy'
        rw [h1]
        exact CharTwo.add_self_eq_zero _⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro y₁ _ y₂ _ heq
      have h := congrArg Subtype.val heq
      funext i b
      have hib := congrFun (congrFun h i) b
      simp only [Pi.add_apply] at hib
      have hadd := congrArg (fun z => z + y₀ i b) hib
      simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
      exact hadd
    · intro ⟨z, hz⟩ _
      refine ⟨z + y₀, ?_, ?_⟩
      · simp only [bphpRestrictAff, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u hu
        have h1 : T (z + y₀) ⟨u, hu⟩ = T z ⟨u, hu⟩ + T y₀ ⟨u, hu⟩ := by
          rw [map_add, LinearMap.add_apply]
        rw [LinearMap.mem_ker.mp hz, LinearMap.zero_apply, zero_add, hT_y0 ⟨u, hu⟩] at h1
        exact h1
      · apply Subtype.ext
        funext i b
        simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcard_ker]
  have hcard_pow : Fintype.card (LinearMap.ker T) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker T)
    simpa only [ZMod.card] using h
  rw [hcard_pow]
  have hT_surj : Function.Surjective T := by
    intro φ
    obtain ⟨Φ, hΦ⟩ := φ.exists_extend
    obtain ⟨x, hx⟩ := bphpDotLinear_bijective.2 Φ
    refine ⟨fun i => x i.1, LinearMap.ext (fun u => ?_)⟩
    change (∑ i : ↥C, ∑ b : Fin ell, u.1 i.1 b * x i.1 b) = φ u
    have h1 : (∑ i : ↥C, ∑ b : Fin ell, u.1 i.1 b * x i.1 b) = bphpDot u.1 x := by
      unfold bphpDot
      rw [Finset.sum_coe_sort C (fun i => ∑ b : Fin ell, u.1 i b * x i b)]
      refine Finset.sum_subset (Finset.subset_univ C) (fun i _ hiC => ?_)
      apply Finset.sum_eq_zero; intro b _
      rw [u.2.2 i hiC, Pi.zero_apply, zero_mul]
    rw [h1, bphpDot_comm]
    have h2 := LinearMap.congr_fun hx u.1
    change bphpDot x u.1 = Φ u.1 at h2
    rw [h2]
    exact LinearMap.congr_fun hΦ u
  have hrank := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top, Subspace.dual_finrank_eq] at hrank
  have hdom : Module.finrank (ZMod 2) (↥C → BphpHole ell) = C.card * ell := by
    rw [Module.finrank_pi_fintype]
    simp [BphpHole]
  rw [hdom] at hrank
  change 2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) =
    2 ^ (C.card * ell - Module.finrank (ZMod 2) ↥U)
  congr 1
  omega

/-- Elementary descending-factorial lower bound:
for all `m ≤ n`, `(n - m + 1)^m * (n - m)! ≤ n!`. -/
lemma pow_mul_factorial_le_factorial : ∀ (m n : ℕ), m ≤ n →
    (n - m + 1) ^ m * (n - m).factorial ≤ n.factorial := by
  intro m
  induction m with
  | zero =>
    intro n _
    simp
  | succ m ih =>
    intro n hmn
    have h1 : n - (m + 1) + 1 ≤ n := by omega
    have h2 : n - (m + 1) + 1 ≤ n - 1 - m + 1 := by omega
    have hprev := ih (n - 1) (by omega)
    have hpow : (n - (m + 1) + 1) ^ m ≤ (n - 1 - m + 1) ^ m := Nat.pow_le_pow_left h2 m
    have hfac : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ n' => exact Nat.factorial_succ n'
    have hsub : n - 1 - m = n - (m + 1) := by omega
    rw [hsub] at hprev
    rw [hfac, pow_succ]
    calc (n - (m + 1) + 1) ^ m * (n - (m + 1) + 1) * (n - (m + 1)).factorial
        = (n - (m + 1) + 1) * ((n - (m + 1) + 1) ^ m * (n - (m + 1)).factorial) := by ring
      _ ≤ n * ((n - 1 - m + 1) ^ m * (n - (m + 1)).factorial) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hpow)
      _ = n * ((n - (m + 1) + 1) ^ m * (n - (m + 1)).factorial) := by
          have : n - 1 - m + 1 = n - (m + 1) + 1 := by omega
          rw [this]
      _ ≤ n * (n - 1).factorial := Nat.mul_le_mul_left n hprev

lemma ell_le_two_pow_sub_two {ell : ℕ} (hell : 4 ≤ ell) : ell ≤ 2 ^ (ell - 2) := by
  induction ell, hell using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [h1, pow_succ]
    have h2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    omega

/-- **Pure-`ℕ` Way 1 Numeric Inequality:**
For `ell ≥ 24`, `k ≥ 18`, `k ≤ 2^ell + 1`, and `k * ell ≤ 3 * r + 3`,
`2^(k * ell - r) * 2^ell * (2^ell + 1 - k)! ≤ (2^ell)!`. -/
lemma way1_numeric_bound {ell k r : ℕ} (hell : 24 ≤ ell) (hk1 : 18 ≤ k)
    (hk2 : k ≤ 2 ^ ell + 1) (hr : k * ell ≤ 3 * r + 3) :
    2 ^ (k * ell - r) * 2 ^ ell * (2 ^ ell + 1 - k).factorial ≤ (2 ^ ell).factorial := by
  let n := 2 ^ ell
  let m := min (k - 1) (3 * 2 ^ (ell - 2))
  have hn4 : 4 * 2 ^ (ell - 2) = n := by
    have : ell = (ell - 2) + 2 := by omega
    change 4 * 2 ^ (ell - 2) = 2 ^ ell
    conv_rhs => rw [this, pow_add]
    ring
  have hm_le_n : m ≤ n := by
    have : m ≤ 3 * 2 ^ (ell - 2) := Nat.min_le_right _ _
    omega
  have hm_le_k1 : m ≤ k - 1 := Nat.min_le_left _ _
  have hfac_step : (2 ^ (ell - 2)) ^ m * (n + 1 - k).factorial ≤ n.factorial := by
    have hbase : 2 ^ (ell - 2) ≤ n - m + 1 := by
      have : m ≤ 3 * 2 ^ (ell - 2) := Nat.min_le_right _ _
      omega
    have hsub_le : n + 1 - k ≤ n - m := by omega
    calc (2 ^ (ell - 2)) ^ m * (n + 1 - k).factorial
        ≤ (n - m + 1) ^ m * (n - m).factorial :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbase m) (Nat.factorial_le hsub_le)
      _ ≤ n.factorial := pow_mul_factorial_le_factorial m n hm_le_n
  have hpow_cube : (2 ^ (k * ell - r) * 2 ^ ell) ^ 3 ≤ ((2 ^ (ell - 2)) ^ m) ^ 3 := by
    have hlhs : (2 ^ (k * ell - r) * 2 ^ ell) ^ 3 = 2 ^ (3 * (k * ell - r) + 3 * ell) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    have hrhs : ((2 ^ (ell - 2)) ^ m) ^ 3 = 2 ^ (3 * (ell - 2) * m) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    rw [hlhs, hrhs]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h3kr : 3 * (k * ell - r) ≤ 2 * (k * ell) + 3 := by omega
    have h2kel : 2 * (k * ell) = 2 * k * ell := by ring
    have hexp : 2 * k * ell + 3 * ell + 3 ≤ 3 * (ell - 2) * m := by
      by_cases hcase : k - 1 ≤ 3 * 2 ^ (ell - 2)
      · have hm_eq : m = k - 1 := Nat.min_eq_left hcase
        rw [hm_eq]
        zify [show 2 ≤ ell by omega, show 1 ≤ k by omega]
        nlinarith
      · have hm_eq : m = 3 * 2 ^ (ell - 2) := Nat.min_eq_right (by omega)
        rw [hm_eq]
        have hel_pow : ell ≤ 2 ^ (ell - 2) := ell_le_two_pow_sub_two (by omega)
        have hk_le : k ≤ 4 * 2 ^ (ell - 2) + 1 := by omega
        zify [show 2 ≤ ell by omega]
        have hkz : (k : ℤ) ≤ 4 * (2 ^ (ell - 2) : ℤ) + 1 := by exact_mod_cast hk_le
        have helz : (ell : ℤ) ≤ (2 ^ (ell - 2) : ℤ) := by exact_mod_cast hel_pow
        nlinarith
    omega
  have hpow : 2 ^ (k * ell - r) * 2 ^ ell ≤ (2 ^ (ell - 2)) ^ m := by
    by_contra hlt
    push Not at hlt
    have hcube_lt : ((2 ^ (ell - 2)) ^ m) ^ 3 < (2 ^ (k * ell - r) * 2 ^ ell) ^ 3 :=
      Nat.pow_lt_pow_left hlt (by norm_num)
    omega
  calc 2 ^ (k * ell - r) * 2 ^ ell * (n + 1 - k).factorial
      ≤ (2 ^ (ell - 2)) ^ m * (n + 1 - k).factorial := Nat.mul_le_mul_right _ hpow
    _ ≤ n.factorial := hfac_step

/-! ### Part 5: Point-Anchored Hall-Closure Filter & Main `Ω(n²)` Theorem -/

/-- Canonical supermodular Hall-closure `Cl_{ℓ/3}(W)` chosen from `exists_hallClosure`. -/
noncomputable def bphpCl {ell : ℕ} (W : Submodule (ZMod 2) (BphpVec ell)) :
    Finset (Fin (2 ^ ell + 1)) :=
  Classical.choose (exists_hallClosure W ((ell : ℝ) / 3))

lemma bphpCl_spec {ell : ℕ} (W : Submodule (ZMod 2) (BphpVec ell)) :
    IsHallClosure W ((ell : ℝ) / 3) (bphpCl W) :=
  Classical.choose_spec (exists_hallClosure W ((ell : ℝ) / 3))

/-- **Point-Anchored Hall-Closure Filter `𝒰_x` (threshold `ℓ/3`, closure cap `c = 17`):**
`H ∈ 𝒰_x` iff `x ∈ H`, `x` is injective on `Cl_{ℓ/3}(H.W)`, and `|Cl_{ℓ/3}(H.W)| ≤ 17`. -/
def bphpFilter {ell : ℕ} (x : BphpVec ell) (H : BphpAff ell) : Prop :=
  H.mem x ∧ Set.InjOn x (bphpCl H.W : Set (Fin (2 ^ ell + 1))) ∧ (bphpCl H.W).card ≤ 17

lemma bphpCl_bot {ell : ℕ} (hell : 1 ≤ ell) :
    bphpCl (⊥ : Submodule (ZMod 2) (BphpVec ell)) = ∅ := by
  have hspec := bphpCl_spec (⊥ : Submodule (ZMod 2) (BphpVec ell))
  have hle := hspec.1 ∅
  have hdim_all : ∀ S : Finset (Fin (2 ^ ell + 1)),
      dimInterVC (⊥ : Submodule (ZMod 2) (BphpVec ell)) S = 0 := fun S => by
    unfold dimInterVC
    rw [bot_inf_eq, finrank_bot]
  unfold hallScore at hle
  rw [hdim_all ∅, hdim_all (bphpCl ⊥)] at hle
  simp only [Nat.cast_zero, Finset.card_empty, mul_zero, sub_self, zero_sub] at hle
  have hpos : (0 : ℝ) < (ell : ℝ) / 3 := by positivity
  have hcard0 : ((bphpCl (⊥ : Submodule (ZMod 2) (BphpVec ell))).card : ℝ) ≤ 0 := by nlinarith
  have hnat0 : (bphpCl (⊥ : Submodule (ZMod 2) (BphpVec ell))).card = 0 := by
    exact_mod_cast le_antisymm hcard0 (Nat.cast_nonneg _)
  exact Finset.card_eq_zero.mp hnat0

lemma bphpFilter_root {ell : ℕ} (hell : 1 ≤ ell) (x : BphpVec ell) :
    bphpFilter x (bphpRootAff ell) := by
  refine ⟨bphpRootAff_mem x, ?_, ?_⟩
  · change Set.InjOn x (bphpCl (⊥ : Submodule (ZMod 2) (BphpVec ell)) : Set _)
    rw [bphpCl_bot hell]; simp
  · change (bphpCl (⊥ : Submodule (ZMod 2) (BphpVec ell))).card ≤ 17
    rw [bphpCl_bot hell]; simp

lemma dimInterVC_bphpCollisionW {ell : ℕ} {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q) :
    dimInterVC (bphpCollisionW p q) {p, q} = ell := by
  have hsub : bphpCollisionW p q ≤ blockSupportSubmodule {p, q} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩ i hi
    have hip : i ≠ p := fun h => hi (by simp [h])
    have hiq : i ≠ q := fun h => hi (by simp [h])
    funext j
    simp [bphpBasisVec, hip, hiq]
  unfold dimInterVC
  rw [inf_eq_left.mpr hsub]
  let f : Fin ell → BphpVec ell := fun b => bphpBasisVec p b + bphpBasisVec q b
  have hli : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hpb := congrFun (congrFun hg p) b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
      smul_eq_mul, f, bphpBasisVec] at hpb
    rw [Finset.sum_eq_single b] at hpb
    · simpa [hpq] using hpb
    · intro j _ hjb
      simp [hpq, hjb.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [bphpCollisionW]
  exact (finrank_span_eq_card hli).trans (Fintype.card_fin ell)

lemma bphpCollisionW_inter_not_pair {ell : ℕ} {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q)
    {S : Finset (Fin (2 ^ ell + 1))} (hnot : ¬ ({p, q} ⊆ S)) :
    dimInterVC (bphpCollisionW p q) S = 0 := by
  have hbot : bphpCollisionW p q ⊓ blockSupportSubmodule S = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvW, hvS⟩
    have hvpq : v p = v q := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hvW
      · rintro _ ⟨b, rfl⟩; funext j; simp [bphpBasisVec, hpq, hpq.symm]
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have hvout : ∀ i, i ≠ p → i ≠ q → v i = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hvW
      · rintro _ ⟨b, rfl⟩ i hip hiq; funext j; simp [bphpBasisVec, hip, hiq]
      · intro _ _ _; rfl
      · intro a b _ _ ha hb i hip hiq; simp [ha i hip hiq, hb i hip hiq]
      · intro c a _ ha i hip hiq; simp [ha i hip hiq]
    have hzero_pq : v p = 0 ∧ v q = 0 := by
      by_cases hpS : p ∈ S
      · have hqS : q ∉ S := fun hq => hnot (Finset.insert_subset_iff.mpr
          ⟨hpS, Finset.singleton_subset_iff.mpr hq⟩)
        have hq0 : v q = 0 := hvS q hqS
        exact ⟨hvpq.trans hq0, hq0⟩
      · have hp0 : v p = 0 := hvS p hpS
        exact ⟨hp0, hvpq.symm.trans hp0⟩
    rw [Submodule.mem_bot]
    funext i
    by_cases hip : i = p
    · subst hip; exact hzero_pq.1
    · by_cases hiq : i = q
      · subst hiq; exact hzero_pq.2
      · exact hvout i hip hiq
  unfold dimInterVC
  rw [hbot, finrank_bot]

lemma bphpFilter_not_axiom {ell : ℕ} (hell : 1 ≤ ell) (x : BphpVec ell)
    {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q) : ¬ bphpFilter x (bphpAxiomAff p q) := by
  rintro ⟨hmem, hinj, _⟩
  have hxy : x p = x q := (bphpAxiomAff_mem_iff p q x).mp hmem
  have hspec := bphpCl_spec (bphpCollisionW p q)
  have hscore_pair : hallScore (bphpCollisionW p q) ((ell : ℝ) / 3) {p, q} = (ell : ℝ) / 3 := by
    unfold hallScore
    rw [dimInterVC_bphpCollisionW hpq, Finset.card_pair hpq]
    push_cast; ring
  have hsub : ({p, q} : Finset _) ⊆ bphpCl (bphpCollisionW p q) := by
    by_contra hnot
    have hdim0 := bphpCollisionW_inter_not_pair hpq hnot
    have hle := hspec.1 {p, q}
    rw [hscore_pair] at hle
    unfold hallScore at hle
    rw [hdim0] at hle
    have hpos : (0 : ℝ) < (ell : ℝ) / 3 := by positivity
    have hnn : (0 : ℝ) ≤ ((ell : ℝ) / 3) * ((bphpCl (bphpCollisionW p q)).card : ℝ) := by
      positivity
    linarith
  exact hpq (hinj (hsub (by simp)) (hsub (by simp)) hxy)

lemma bphpFilter_weak {ell : ℕ} (x : BphpVec ell) {H₁ H₂ : BphpAff ell}
    (hsub : ∀ y, H₁.mem y → H₂.mem y) (h1 : bphpFilter x H₁) : bphpFilter x H₂ := by
  have hWle : H₂.W ≤ H₁.W := bphpAff_subset_imp_W_le hsub
  have hClsub : bphpCl H₂.W ⊆ bphpCl H₁.W :=
    hallClosure_mono hWle (bphpCl_spec H₂.W) (bphpCl_spec H₁.W)
  exact ⟨hsub x h1.1, h1.2.1.mono (Finset.coe_subset.mpr hClsub),
    (Finset.card_le_card hClsub).trans h1.2.2⟩

/-- **Crossing Bound at Any Single `RES` Node:**
For `ℓ ≥ 24`, at most `137 * (2^ℓ)!` surjections in `ℬ_n` cross any given `RES` node of `P`. -/
theorem bphpFilter_res_crossing_le {ell : ℕ} (hell : 24 ≤ ell)
    (P : BphpDagResXor ell) (i : Fin P.size) :
    (bphpCrossers P (bphpSurj ell) bphpFilter i).card ≤ 137 * (2 ^ ell).factorial := by
  classical
  cases hr : P.rule i with
  | axiom_step _ _ _ _ =>
    have hempty : bphpCrossers P (bphpSurj ell) bphpFilter i = ∅ := by
      ext x; simp [bphpCrossers, IsResCrossing, hr]
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  | weak_step _ _ _ =>
    have hempty : bphpCrossers P (bphpSurj ell) bphpFilter i = ∅ := by
      ext x; simp [bphpCrossers, IsResCrossing, hr]
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  | res_step u₁ u₂ _ _ a hW₁ hW₂ hcov =>
    let H := P.nodes i
    let W' := H.W ⊔ Submodule.span (ZMod 2) {a}
    let C₁ := bphpCl W'
    by_cases hCsmall : C₁.card ≤ 17
    · -- **Way 2 (`|C₁| ≤ 17`):** Every crossing `x` must fail injectivity on `C₁`.
      have hsub : bphpCrossers P (bphpSurj ell) bphpFilter i ⊆ bphpNonInj C₁ := by
        intro x hx
        simp only [bphpCrossers, Finset.mem_filter] at hx
        rcases hx with ⟨hxB, hcr⟩
        unfold IsResCrossing at hcr
        rw [hr] at hcr
        rcases hcr with ⟨hUi, hn1, hn2⟩
        simp only [bphpNonInj, Finset.mem_filter]
        refine ⟨hxB, fun hinj => ?_⟩
        rcases hcov x hUi.1 with hmem1 | hmem2
        · exact hn1 ⟨hmem1, by rw [hW₁]; exact hinj, by rw [hW₁]; exact hCsmall⟩
        · exact hn2 ⟨hmem2, by rw [hW₂]; exact hinj, by rw [hW₂]; exact hCsmall⟩
      have h1 := Finset.card_le_card hsub
      have h2 := card_bphpSurj_not_injOn_le C₁ hCsmall
      have h136 : (17 : ℕ).choose 2 ≤ 137 := by decide
      have h3 := Nat.mul_le_mul_right (2 ^ ell).factorial h136
      exact le_trans h1 (le_trans h2 h3)
    · -- **Way 1 (`|C₁| ≥ 18`):** Every crossing `x` lies in `H`, hence its restriction `x|_{C₁}`
      -- satisfies all `r = dim(H.W ∩ V_{C₁})` equations of `H.W ∩ V_{C₁}`.
      have hk1 : 18 ≤ C₁.card := by omega
      have hk2 : C₁.card ≤ 2 ^ ell + 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ C₁
      have hrank_lb : C₁.card * ell ≤ 3 * dimInterVC H.W C₁ + 3 := by
        have hspec := bphpCl_spec W'
        have hge0 : hallScore W' ((ell : ℝ) / 3) ∅ ≤ hallScore W' ((ell : ℝ) / 3) C₁ := hspec.1 ∅
        have hempty_score : hallScore W' ((ell : ℝ) / 3) ∅ = 0 := by
          unfold hallScore dimInterVC
          have hbot : W' ⊓ blockSupportSubmodule (∅ : Finset (Fin (2 ^ ell + 1))) = ⊥ := by
            rw [eq_bot_iff]; intro v ⟨_, hv⟩; rw [Submodule.mem_bot]
            funext p; exact hv p (Finset.notMem_empty p)
          rw [hbot, finrank_bot]; simp
        rw [hempty_score] at hge0
        unfold hallScore at hge0
        have h3W' : (C₁.card : ℝ) * (ell : ℝ) ≤ 3 * (dimInterVC W' C₁ : ℝ) := by linarith
        have h3W'_nat : C₁.card * ell ≤ 3 * dimInterVC W' C₁ := by exact_mod_cast h3W'
        have hstep : dimInterVC W' C₁ ≤ dimInterVC H.W C₁ + 1 :=
          dimInterVC_add_span_le H.W a C₁
        omega
      let Yaff := bphpRestrictAff H C₁
      have hsub : bphpCrossers P (bphpSurj ell) bphpFilter i ⊆
          Yaff.biUnion (fun y => (bphpSurj ell).filter (fun x => ∀ p : ↥C₁, x p.1 = y p)) := by
        intro x hx
        simp only [bphpCrossers, Finset.mem_filter] at hx
        rcases hx with ⟨hxB, hcr⟩
        unfold IsResCrossing at hcr
        rw [hr] at hcr
        have hxH : H.mem x := hcr.1.1
        refine Finset.mem_biUnion.mpr ⟨fun p : ↥C₁ => x p.1, ?_,
          Finset.mem_filter.mpr ⟨hxB, fun _ => rfl⟩⟩
        simp only [Yaff, bphpRestrictAff, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u hu
        have hdot_eq : (∑ p : ↥C₁, ∑ b : Fin ell, u p.1 b * x p.1 b) = bphpDot u x := by
          unfold bphpDot
          rw [Finset.sum_coe_sort C₁ (fun p => ∑ b : Fin ell, u p b * x p b)]
          refine Finset.sum_subset (Finset.subset_univ C₁) (fun p _ hpC => ?_)
          apply Finset.sum_eq_zero; intro b _
          rw [hu.2 p hpC, Pi.zero_apply, zero_mul]
        rw [hdot_eq]
        exact hxH u hu.1
      have hYcard : Yaff.card = 2 ^ (C₁.card * ell - dimInterVC H.W C₁) :=
        card_restrict_aff_eq H C₁
      have h1 := Finset.card_le_card hsub
      have h2 : (Yaff.biUnion (fun y => (bphpSurj ell).filter
          (fun x => ∀ p : ↥C₁, x p.1 = y p))).card ≤
          ∑ y ∈ Yaff, ((bphpSurj ell).filter (fun x => ∀ p : ↥C₁, x p.1 = y p)).card :=
        Finset.card_biUnion_le
      have h3 : ∑ y ∈ Yaff, ((bphpSurj ell).filter (fun x => ∀ p : ↥C₁, x p.1 = y p)).card ≤
          ∑ _y ∈ Yaff, (2 ^ ell * (2 ^ ell + 1 - C₁.card).factorial) :=
        Finset.sum_le_sum (fun y _ => card_bphpSurj_restrict_le C₁ y)
      have h4 : ∑ _y ∈ Yaff, (2 ^ ell * (2 ^ ell + 1 - C₁.card).factorial) =
          2 ^ (C₁.card * ell - dimInterVC H.W C₁) * 2 ^ ell *
            (2 ^ ell + 1 - C₁.card).factorial := by
        simp only [Finset.sum_const, smul_eq_mul, hYcard]; ring
      have h5 := way1_numeric_bound hell hk1 hk2 hrank_lb
      have h6 : (2 ^ ell).factorial ≤ 137 * (2 ^ ell).factorial :=
        Nat.le_mul_of_pos_left _ (by norm_num)
      omega

/-- **MAIN THEOREM (Unconditional `Ω(n²)` Lower Bound for Unrestricted General `DAG Res(⊕)`):**
For every `ℓ ≥ 24` and every **Unrestricted General `DAG Res(⊕)`** refutation `P` of the bundled
collision-axiom encoding of `BPHP(2^ℓ + 1 → 2^ℓ)` (arbitrary DAG sharing, arbitrary depth,
arbitrary re-asking, arbitrary `WEAK` steps):
  `274 * P.size ≥ 2^ℓ * (2^ℓ + 1)`.
For the standard CNF encoding, see `bphp_cnf_dag_res_xor_quadratic_lb`
(`548 * P.size ≥ 2^ℓ * (2^ℓ + 1)`). -/
theorem bphp_general_dag_res_xor_quadratic_lb {ell : ℕ} (hell : 24 ≤ ell)
    (P : BphpDagResXor ell) :
    2 ^ ell * (2 ^ ell + 1) ≤ 274 * P.size := by
  have h1 : (bphpSurj ell).card ≤ P.size * (137 * (2 ^ ell).factorial) :=
    filter_size_lower_bound P (bphpSurj ell) bphpFilter
      (fun x _ => bphpFilter_root (by omega) x)
      (fun x _ _ _ hpq => bphpFilter_not_axiom (by omega) x hpq)
      (fun x _ _ _ hsub => bphpFilter_weak x hsub)
      (137 * (2 ^ ell).factorial)
      (fun i => bphpFilter_res_crossing_le hell P i)
  have h2 : 2 * (bphpSurj ell).card = (2 ^ ell + 1) * 2 ^ ell * (2 ^ ell).factorial :=
    two_mul_card_bphpSurj ell
  have h3 : (2 ^ ell + 1) * 2 ^ ell * (2 ^ ell).factorial ≤
      (274 * P.size) * (2 ^ ell).factorial := by
    calc (2 ^ ell + 1) * 2 ^ ell * (2 ^ ell).factorial
        = 2 * (bphpSurj ell).card := h2.symm
      _ ≤ 2 * (P.size * (137 * (2 ^ ell).factorial)) := Nat.mul_le_mul_left 2 h1
      _ = (274 * P.size) * (2 ^ ell).factorial := by ring
  have hpos : 0 < (2 ^ ell).factorial := Nat.factorial_pos _
  have h4 := Nat.le_of_mul_le_mul_right h3 hpos
  linarith

end DagResXorSuperpoly
