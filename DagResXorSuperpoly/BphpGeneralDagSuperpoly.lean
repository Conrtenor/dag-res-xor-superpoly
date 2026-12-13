/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import DagResXorSuperpoly.BphpGeneralDagQuadratic
import DagResXorSuperpoly.VandermondeRmPromotion
import Mathlib.Data.Nat.Log

/-!
# Unconditional Superpolynomial `n^{Ω(log log n)}` Bound for Unrestricted General `DAG Res(⊕)`

Proves an **unconditional superpolynomial size lower bound** for **Unrestricted General
`DAG Res(⊕)`** (arbitrary DAG sharing, arbitrary depth, arbitrary re-asking, arbitrary `WEAK`
steps) refuting the **bundled collision-axiom encoding** of the Bit Pigeonhole Principle
`BPHP(2^ℓ + 1 → 2^ℓ)` (axioms `A_{p, q} = {x | x p = x q}`). See `BphpCnfTransfer.lean` for
the exact factor-2 simulation transferring all bounds below to the **standard CNF encoding**
(`A_{p, q, v} = {x | x p = v ∧ x q = v}`):

1. **Exact Binomial Lower Bound (`bphp_general_dag_res_xor_binom_lb`):**
   For every `ℓ ≥ 240` and every `P : BphpDagResXor ℓ`, with `W = ℓ²`, `τ = ℓ / 3`, `d = ℓ / 4`,
   `maxC = W / τ`, `t = Nat.log 2 (maxC * maxC) + 1`, `Δ = t * maxC`, `W_prom = W + Δ`:
   `∑ i < d, choose (W_prom + d) i ≤ P.size * ∑ i < d, choose (Δ + d) i`.
2. **Explicit `n^{Ω(log log n)}` Bound (`bphp_general_dag_res_xor_superpoly_explicit`):**
   For every `ℓ ≥ 240` and every `P : BphpDagResXor ℓ`:
   `((W_prom + 1) / (Δ + d)) ^ (d - 1) ≤ d * P.size`.
3. **Unconditional Superpolynomial Theorem (`bphp_general_dag_res_xor_superpoly`):**
   For every polynomial degree `C : ℕ`, there exists `ℓ₀ : ℕ` such that for all `ℓ ≥ ℓ₀` and
   every Unrestricted General `DAG Res(⊕)` refutation `P` of `BPHP(2^ℓ + 1 → 2^ℓ)`:
     `(2 ^ ℓ) ^ C ≤ P.size`.
-/

namespace DagResXorSuperpoly

open scoped BigOperators

/-! ### Part 1: Isometric Transfer from `BphpVec ell` to `Fin ((2^ell + 1) * ell) → ZMod 2` -/

/-- Ambient bit-dimension `N = (2^ℓ + 1) * ℓ` of `BPHP(2^ℓ + 1 → 2^ℓ)`. -/
abbrev bphpDim (ell : ℕ) : ℕ := (2 ^ ell + 1) * ell

/-- `𝔽₂`-linear isomorphism `BphpVec ell ≃ₗ[ZMod 2] (Fin (bphpDim ell) → ZMod 2)`. -/
def bphpToVec {ell : ℕ} : BphpVec ell ≃ₗ[ZMod 2] (Fin (bphpDim ell) → ZMod 2) where
  toFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun y p b := y (finProdFinEquiv (p, b))
  left_inv x := by funext p b; simp
  right_inv y := by funext k; dsimp; rw [finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bphpToVec_dot {ell : ℕ} (a x : BphpVec ell) :
    vecDot (bphpToVec a) (bphpToVec x) = bphpDot a x := by
  unfold vecDot bphpDot
  have h1 : ∑ k : Fin (bphpDim ell), bphpToVec a k * bphpToVec x k =
      ∑ pb : Fin (2 ^ ell + 1) × Fin ell, a pb.1 pb.2 * x pb.1 pb.2 := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => ?_
    rfl
  rw [h1, Fintype.sum_prod_type]

/-- Transfer a `BphpAff ell` to an `AffSub (bphpDim ell)`. -/
def bphpToAff {ell : ℕ} (H : BphpAff ell) : AffSub (bphpDim ell) :=
  ⟨H.W.map bphpToVec.toLinearMap, bphpToVec H.x₀⟩

lemma bphpToAff_codim {ell : ℕ} (H : BphpAff ell) :
    (bphpToAff H).codim = Module.finrank (ZMod 2) H.W := by
  unfold AffSub.codim bphpToAff
  exact LinearEquiv.finrank_map_eq bphpToVec H.W

lemma bphpToAff_mem_iff {ell : ℕ} (H : BphpAff ell) (x : BphpVec ell) :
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
noncomputable def hallCl {ell : ℕ} (tau : ℕ) (W : Submodule (ZMod 2) (BphpVec ell)) :
    Finset (Fin (2 ^ ell + 1)) :=
  Classical.choose (exists_hallClosure W (tau : ℝ))

lemma hallCl_spec {ell : ℕ} (tau : ℕ) (W : Submodule (ZMod 2) (BphpVec ell)) :
    IsHallClosure W (tau : ℝ) (hallCl tau W) :=
  Classical.choose_spec (exists_hallClosure W (tau : ℝ))

lemma hallCl_mono {ell : ℕ} (tau : ℕ) {W₁ W₂ : Submodule (ZMod 2) (BphpVec ell)} (hle : W₁ ≤ W₂) :
    hallCl tau W₁ ⊆ hallCl tau W₂ :=
  hallClosure_mono hle (hallCl_spec tau W₁) (hallCl_spec tau W₂)

/-- Size bound: `tau * |Cl_τ(W)| ≤ dim(W)`. -/
lemma hallCl_card_mul_le {ell : ℕ} (tau : ℕ) (W : Submodule (ZMod 2) (BphpVec ell)) :
    tau * (hallCl tau W).card ≤ Module.finrank (ZMod 2) W := by
  have hge := (hallCl_spec tau W).1 ∅
  have h0 : hallScore W (tau : ℝ) ∅ = 0 := by
    unfold hallScore dimInterVC
    have hbot : W ⊓ blockSupportSubmodule (ell := ell) (∅ : Finset (Fin (2 ^ ell + 1))) = ⊥ := by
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
lemma mem_bphpCollisionW_props {ell : ℕ} {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q)
    {v : BphpVec ell} (hv : v ∈ bphpCollisionW p q) :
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
lemma finrank_bphpCollisionW {ell : ℕ} {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q) :
    Module.finrank (ZMod 2) (bphpCollisionW p q) = ell := by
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
lemma bphpCollisionW_inf_blockSupport_eq_bot {ell : ℕ} {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q)
    {S : Finset (Fin (2 ^ ell + 1))} (hnot : ¬ (p ∈ S ∧ q ∈ S)) :
    bphpCollisionW p q ⊓ blockSupportSubmodule S = ⊥ := by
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
    {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q) :
    p ∈ hallCl tau (bphpCollisionW p q) ∧ q ∈ hallCl tau (bphpCollisionW p q) := by
  classical
  set W := bphpCollisionW p q
  set C := hallCl tau W
  have hsub_pq : W ≤ blockSupportSubmodule ({p, q} : Finset (Fin (2 ^ ell + 1))) := by
    intro v hv r hr
    have hrp : r ≠ p := fun h => hr (by simp [h])
    have hrq : r ≠ q := fun h => hr (by simp [h])
    exact (mem_bphpCollisionW_props hpq hv).1 r hrp hrq
  have hdim_pq : dimInterVC W ({p, q} : Finset (Fin (2 ^ ell + 1))) = ell := by
    unfold dimInterVC
    rw [inf_eq_left.mpr hsub_pq]
    exact finrank_bphpCollisionW hpq
  have hcard_pq : ({p, q} : Finset (Fin (2 ^ ell + 1))).card = 2 := Finset.card_pair hpq
  have hscore_pos : 0 < hallScore W (tau : ℝ) ({p, q} : Finset (Fin (2 ^ ell + 1))) := by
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
lemma bphp_pair_collision_le {ell tau : ℕ} (H K : BphpAff ell)
    (hKW : K.W ≤ H.W ⊔ blockSupportSubmodule (hallCl tau H.W))
    {p q : Fin (2 ^ ell + 1)} (hpq : p ≠ q)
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
    let x₀ : BphpVec ell := bphpToVec.symm y₀
    have hx₀K : K.mem x₀ := (bphpToAff_mem_iff K x₀).mp (by
      simpa [x₀] using (Finset.mem_filter.mp hy₀).1)
    have hx₀pq : x₀ p = x₀ q := (Finset.mem_filter.mp hy₀).2
    -- `S_coll = (bphpToAff K').points` for `K' = ⟨K.W ⊔ bphpCollisionW p q, x₀⟩`.
    let K' : BphpAff ell := ⟨K.W ⊔ bphpCollisionW p q, x₀⟩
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
    set C' := C ∪ ({p, q} : Finset (Fin (2 ^ ell + 1)))
    have hinf_le : Module.finrank (ZMod 2) ↥(K.W ⊓ bphpCollisionW p q) ≤ 2 * tau := by
      let D := K.W ⊓ bphpCollisionW p q
      let VC := blockSupportSubmodule (ell := ell) C
      let VC' := blockSupportSubmodule (ell := ell) C'
      have hVC_le : VC ≤ VC' := fun v hv r hr => hv r (fun hC => hr (Finset.mem_union_left _ hC))
      have hcoll_le : bphpCollisionW p q ≤ VC' := fun v hv r hr => by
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
        have hsub : D ⊓ VC ≤ bphpCollisionW p q ⊓ VC :=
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
        calc C'.card ≤ C.card + ({p, q} : Finset (Fin (2 ^ ell + 1))).card :=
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
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq K.W (bphpCollisionW p q)
    rw [finrank_bphpCollisionW hpq] at hmod
    have hcodK' : Module.finrank (ZMod 2) K'.W ≤ bphpDim ell := by
      have h := (bphpToAff K').codim_le
      rwa [bphpToAff_codim] at h
    have hleK : Module.finrank (ZMod 2) K.W ≤ Module.finrank (ZMod 2) K'.W :=
      Submodule.finrank_mono le_sup_left
    change Module.finrank (ZMod 2) K'.W +
      Module.finrank (ZMod 2) ↥(K.W ⊓ bphpCollisionW p q) =
      Module.finrank (ZMod 2) K.W + ell at hmod
    omega

/-! ### Part 3: Existence of Separating Linear Hash `A : Fin t → BphpHole ell →ₗ[ZMod 2] ZMod 2` -/

/-- **Linear-Hash Separation Lemma:**
If `x` is injective on `C` and `C.card * C.card < 2 ^ t`, then there exist `t` linear functionals
`A : Fin t → BphpHole ell` separating all distinct pairs `p ≠ q` in `C`. -/
lemma exists_separating_linear_hash {ell t : ℕ}
    (C : Finset (Fin (2 ^ ell + 1))) (x : BphpVec ell)
    (hinj : Set.InjOn x (C : Set (Fin (2 ^ ell + 1))))
    (ht : C.card * C.card < 2 ^ t) :
    ∃ A : Fin t → BphpHole ell,
      ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∃ j : Fin t, vecDot (A j) (x p) ≠ vecDot (A j) (x q) := by
  classical
  let AllA : Finset (Fin t → BphpHole ell) := Finset.univ
  have hAllA : AllA.card = 2 ^ (t * ell) := by
    simp only [AllA, Finset.card_univ, Fintype.card_pi, BphpHole, ZMod.card, Finset.prod_const,
      Fintype.card_fin]
    rw [← pow_mul, mul_comm ell t]
  let Pairs : Finset (Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) :=
    (C ×ˢ C).filter (fun pq => pq.1 ≠ pq.2)
  let Bad (pq : Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) : Finset (Fin t → BphpHole ell) :=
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

/-- Ambient dimension check: `bphpWProm ell + bphpD ell ≤ bphpDim ell` for `ell ≥ 240`. -/
lemma bphp_ambient_dim_ok {ell : ℕ} (hell : 240 ≤ ell) :
    bphpWProm ell + bphpD ell ≤ bphpDim ell := by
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
    _ ≤ (2 ^ ell + 1) * ell := Nat.mul_le_mul_right ell h2ell

/-- **Pillar 4 Core Lemma (Zero-Gap Truncation Forces Full Promotion):**
Let `P : BphpDagResXor ell` (`ell ≥ 240`). Let `highNodes` be the nodes `i : Fin P.size` with
`codim (P.nodes i) ≥ bphpW ell`, and `U₀ = ⋃_{i ∈ highNodes} (bphpToAff (P.nodes i)).points`.
Then `promClosure (bphpWProm ell) (bphpD ell) U₀ = Finset.univ`! -/
theorem bphp_truncation_forces_prom_univ {ell : ℕ} (hell : 240 ≤ ell) (P : BphpDagResXor ell) :
    let highNodes : Finset (Fin P.size) :=
      Finset.univ.filter (fun i => bphpW ell ≤ (bphpToAff (P.nodes i)).codim)
    let U₀ : Finset (Fin (bphpDim ell) → ZMod 2) :=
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
  -- Pick `y_root ∉ Ustar` to witness `ℱ (bphpRootAff ell)`.
  obtain ⟨y_root, hy_root⟩ : ∃ y : Fin (bphpDim ell) → ZMod 2, y ∉ Ustar := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  -- Define the `WEAK`-closed, `RES`-closed, axiom-free filter `ℱ`.
  let ℱ : BphpAff ell → Prop := fun H =>
    (bphpToAff H).codim < W ∧
    ∃ x : BphpVec ell, H.mem x ∧ bphpToVec x ∉ Ustar ∧
      Set.InjOn x (hallCl tau H.W : Set (Fin (2 ^ ell + 1)))
  -- 1. Root `bphpRootAff ell` satisfies `ℱ` (its Hall-closure is `∅`).
  have hroot : ℱ (bphpRootAff ell) := by
    have hfin0 : Module.finrank (ZMod 2) (bphpRootAff ell).W = 0 :=
      finrank_bot (ZMod 2) (BphpVec ell)
    have hcod0 : (bphpToAff (bphpRootAff ell)).codim = 0 := by
      rw [bphpToAff_codim, hfin0]
    have hWpos : 0 < W := by unfold W bphpW; nlinarith
    have hCl0 : hallCl tau (bphpRootAff ell).W = ∅ := by
      have hmul := hallCl_card_mul_le tau (bphpRootAff ell).W
      rw [hfin0] at hmul
      have htau_pos : 0 < tau := by unfold tau bphpTau; omega
      have hcard0 : (hallCl tau (bphpRootAff ell).W).card = 0 := by nlinarith
      exact Finset.card_eq_zero.mp hcard0
    refine ⟨by omega, bphpToVec.symm y_root, bphpRootAff_mem _, by simpa using hy_root, ?_⟩
    rw [hCl0]; simp
  -- 2. Axioms `bphpAxiomAff p q` (`p ≠ q`) NEVER satisfy `ℱ`.
  have hax : ∀ p q, p ≠ q → ¬ ℱ (bphpAxiomAff p q) := by
    intro p q hpq ⟨_, x, hxmem, _, hinj⟩
    have htau : 2 * tau < ell := by unfold tau bphpTau; omega
    obtain ⟨hp, hq⟩ := hallCl_axiom_contains_pair htau hpq
    have hxpq : x p = x q := (bphpAxiomAff_mem_iff p q x).mp hxmem
    exact hpq (hinj hp hq hxpq)
  -- 3. `WEAK`-closure (ZERO GAP!).
  have hweak : ∀ H₁ H₂ : BphpAff ell, (∀ x, H₁.mem x → H₂.mem x) → ℱ H₁ → ℱ H₂ := by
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
    let hashVec (p : Fin (2 ^ ell + 1)) (j : Fin (bphpHashT ell)) : BphpVec ell :=
      fun r b => if r = p then A j b else 0
    have hhash_dot : ∀ p j (y : BphpVec ell),
        bphpDot (hashVec p j) y = vecDot (A j) (y p) := fun p j y => by
      unfold bphpDot vecDot hashVec
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; apply Finset.sum_eq_zero; intro b _; simp [hrp]
      · intro h; exact absurd (Finset.mem_univ p) h
    let hashSet : Finset (BphpVec ell) :=
      (C ×ˢ (Finset.univ : Finset (Fin (bphpHashT ell)))).image (fun pj => hashVec pj.1 pj.2)
    let K : BphpAff ell := ⟨H.W ⊔ Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell)), x⟩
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
        (Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell)))
      have hsp : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell))) ≤ hashSet.card := by
        let hs : Set (BphpVec ell) := ↑hashSet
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
          ↥(H.W ⊔ Submodule.span (ZMod 2) (hashSet : Set (BphpVec ell))) ≤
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
    let BadPairs : Finset (Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) :=
      (C' ×ˢ C').filter (fun pq => pq.1 ≠ pq.2 ∧ ¬ (pq.1 ∈ C ∧ pq.2 ∈ C))
    let Coll (pq : Fin (2 ^ ell + 1) × Fin (2 ^ ell + 1)) :
        Finset (Fin (bphpDim ell) → ZMod 2) :=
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
    let z : BphpVec ell := bphpToVec.symm y_good
    have hzK : K.mem z := (bphpToAff_mem_iff K z).mp (by
      simpa [z] using (Finset.mem_sdiff.mp hy_sdiff).1)
    have hzU : bphpToVec z ∉ Ustar := by
      simpa [z] using (Finset.mem_sdiff.mp hy_sdiff).2
    have hzH : H.mem z := fun w hw =>
      (hzK w (Submodule.mem_sup_left hw)).trans (hxi w hw)
    -- `z` is injective on `C'`!
    have hzinj : Set.InjOn z (C' : Set (Fin (2 ^ ell + 1))) := by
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
theorem bphp_general_dag_res_xor_binom_lb {ell : ℕ} (hell : 240 ≤ ell) (P : BphpDagResXor ell) :
    (∑ i ∈ Finset.range (bphpD ell), Nat.choose (bphpWProm ell + bphpD ell) i) ≤
      P.size * (∑ i ∈ Finset.range (bphpD ell), Nat.choose (bphpDelta ell + bphpD ell) i) := by
  classical
  let highNodes : Finset (Fin P.size) :=
    Finset.univ.filter (fun i => bphpW ell ≤ (bphpToAff (P.nodes i)).codim)
  let K := highNodes.card
  let e : Fin K ≃ highNodes := (Fintype.equivFinOfCardEq (Fintype.card_coe highNodes)).symm
  let E : Fin K → AffSub (bphpDim ell) := fun j => bphpToAff (P.nodes (e j).1)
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
  have hNpos : 0 < bphpDim ell := by unfold bphpDim; positivity
  have hNWd : bphpWProm ell + bphpD ell ≤ bphpDim ell := bphp_ambient_dim_ok hell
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
every Unrestricted General `DAG Res(⊕)` refutation `P` of `BPHP(2^ℓ + 1 → 2^ℓ)`:
  `q ^ (bphpD ℓ - 1) ≤ bphpD ℓ * P.size`. -/
theorem bphp_general_dag_res_xor_superpoly_explicit {ell q : ℕ} (hell : 240 ≤ ell)
    (hq : q * (bphpDelta ell + bphpD ell) ≤ bphpWProm ell + 1)
    (P : BphpDagResXor ell) :
    q ^ (bphpD ell - 1) ≤ bphpD ell * P.size := by
  have hbinom := bphp_general_dag_res_xor_binom_lb hell P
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
encoding of `BPHP(2^ℓ + 1 → 2^ℓ)` (arbitrary DAG sharing, arbitrary depth, arbitrary re-asking,
arbitrary `WEAK` steps):
  `(2 ^ ℓ) ^ C ≤ P.size`.
For the standard CNF encoding, see `bphp_cnf_dag_res_xor_superpoly`. -/
theorem bphp_general_dag_res_xor_superpoly (C : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell → ∀ P : BphpDagResXor ell,
      (2 ^ ell) ^ C ≤ P.size := by
  let q : ℕ := 2 ^ (4 * (C + 2))
  -- Choose `ell₀` large enough that `ell ≥ 240`, `q * (Δ + d) ≤ W`, and `d * 2^(C*ell) ≤ q^(d-1)`.
  let ell₀ : ℕ := max 240 (max (1024 * q * q) (32 * (C + 2)))
  refine ⟨ell₀, fun ell hell P => ?_⟩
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
  have hexpl := bphp_general_dag_res_xor_superpoly_explicit h240 hq_ok P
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

end DagResXorSuperpoly
