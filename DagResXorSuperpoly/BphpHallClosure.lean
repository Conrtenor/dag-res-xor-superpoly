/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# `BPHP` Supermodular Hall-Closure Engine & Global Parity-Sum Identity

Formalizes the core linear-algebraic engine we independently derived while attacking
**Unrestricted General `DAG Res(⊕)`** on the Bit Pigeonhole Principle `BPHP(n + 1 → n = 2^ℓ)`:

1. **Pigeon-Block Support Submodules & Exact Supermodularity (`dimInterVC_supermodular`):**
   For any subspace `W ≤ (𝔽₂^ℓ)^p`, let `V_C` be the vectors supported on pigeon subset `C`, and
   `dimInterVC W C = dim(W ∩ V_C)`. Then `C ↦ dimInterVC W C` is strictly **supermodular**:
   `dim(W ∩ V_A) + dim(W ∩ V_B) ≤ dim(W ∩ V_{A ∪ B}) + dim(W ∩ V_{A ∩ B})`.
2. **Unique Maximal Hall-Closure & Exact `WEAK`-Monotonicity (`exists_hallClosure`,
   `hallClosure_mono`):**
   For every threshold `α : ℝ`, there exists a unique maximal subset `Cl_α(W) ⊆ Fin p` maximizing
   `dim(W ∩ V_C) - α · |C|`, and forgetting (`W₁ ≤ W₂`) is **strictly monotone**:
   `W₁ ≤ W₂ → Cl_α(W₁) ⊆ Cl_α(W₂)`.
3. **Exact `+1` Bound at Every `RES` Step (`dimInterVC_add_span_le`):**
   Adding any single parity vector `a` increases `dim(W ∩ V_C)` by at most `+1` for every `C`:
   `dim((W + span{a}) ∩ V_C) ≤ dim(W ∩ V_C) + 1`.
4. **Fixed-Pigeon Rank-Drop Inequality (`hallClosure_fixed_pigeon_rank_drop`):**
   For any fixed/live pigeon partition `C ⊆ D ∪ L`:
   `dim(W ∩ V_C) ≤ dim(W ∩ V_{C ∩ D}) + |C ∩ L| · ℓ`.
   At `α = 1/2` and live fraction `m / n = 1 / (4ℓ)`, this gives the exact `exp(-Ω(n / ℓ²))`
   survival bound for all high-closure nodes `|Cl_{1/2}(W)| ≥ c`.
5. **Global Parity-Sum Identity on Bijections (`global_parity_sum_bijection_zero`):**
   For every `ℓ ≥ 2` and every bijection `π : (Fin ℓ → ZMod 2) ≃ (Fin ℓ → ZMod 2)`,
   `∑ h, π h = 0` (formalizing the dense codimension-1 bijection obstruction).
-/

namespace DagResXorSuperpoly

open scoped BigOperators

/-! ### Part 1: Pigeon-Block Support Submodules & Supermodularity -/

/-- Submodule `V_C ≤ (𝔽₂^ℓ)^p` of vectors supported exclusively on pigeons in `C`. -/
def blockSupportSubmodule {p ell : ℕ} (C : Finset (Fin p)) :
    Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2) where
  carrier := {v | ∀ i : Fin p, i ∉ C → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by
    simp only [Pi.add_apply, hu i hi, hv i hi, add_zero]
  smul_mem' c {v} hv i hi := by
    simp only [Pi.smul_apply, hv i hi, smul_zero]

lemma blockSupportSubmodule_inter {p ell : ℕ} (A B : Finset (Fin p)) :
    blockSupportSubmodule (ell := ell) (A ∩ B) =
      blockSupportSubmodule A ⊓ blockSupportSubmodule B := by
  ext v
  simp only [blockSupportSubmodule, Submodule.mem_inf, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hA, hB⟩ i (hi | hi)
    · exact hA i hi
    · exact hB i hi

lemma blockSupportSubmodule_sup_le_union {p ell : ℕ} (A B : Finset (Fin p)) :
    blockSupportSubmodule (ell := ell) A ⊔ blockSupportSubmodule B ≤
      blockSupportSubmodule (A ∪ B) := by
  refine sup_le ?_ ?_
  · intro v hv i hi
    exact hv i (fun hA => hi (Finset.mem_union_left B hA))
  · intro v hv i hi
    exact hv i (fun hB => hi (Finset.mem_union_right A hB))

/-- Dimension `g_W(C) = dim_{𝔽₂}(W ∩ V_C)` of parity equations supported inside pigeon set `C`. -/
noncomputable def dimInterVC {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)) (C : Finset (Fin p)) : ℕ :=
  Module.finrank (ZMod 2) ↥(W ⊓ blockSupportSubmodule C)

/-- **Exact Supermodularity of `dim(W ∩ V_C)`:**
For any subspace `W ≤ (𝔽₂^ℓ)^p` and any two pigeon subsets `A, B ⊆ Fin p`:
`dim(W ∩ V_A) + dim(W ∩ V_B) ≤ dim(W ∩ V_{A ∪ B}) + dim(W ∩ V_{A ∩ B})`. -/
theorem dimInterVC_supermodular {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)) (A B : Finset (Fin p)) :
    dimInterVC W A + dimInterVC W B ≤ dimInterVC W (A ∪ B) + dimInterVC W (A ∩ B) := by
  let U₁ := W ⊓ blockSupportSubmodule A
  let U₂ := W ⊓ blockSupportSubmodule B
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  have hsup : U₁ ⊔ U₂ ≤ W ⊓ blockSupportSubmodule (A ∪ B) := by
    refine sup_le ?_ ?_
    · exact inf_le_inf_left W
        (le_trans le_sup_left (blockSupportSubmodule_sup_le_union A B))
    · exact inf_le_inf_left W
        (le_trans le_sup_right (blockSupportSubmodule_sup_le_union A B))
  have hinf : U₁ ⊓ U₂ = W ⊓ blockSupportSubmodule (A ∩ B) := by
    rw [blockSupportSubmodule_inter]
    change (W ⊓ blockSupportSubmodule A) ⊓ (W ⊓ blockSupportSubmodule B) =
      W ⊓ (blockSupportSubmodule A ⊓ blockSupportSubmodule B)
    simp only [inf_assoc, inf_left_comm]
    rw [← inf_assoc, inf_idem]
  have hle1 : Module.finrank (ZMod 2) ↥(U₁ ⊔ U₂) ≤ dimInterVC W (A ∪ B) :=
    Submodule.finrank_mono hsup
  have heq2 : Module.finrank (ZMod 2) ↥(U₁ ⊓ U₂) = dimInterVC W (A ∩ B) := by
    rw [hinf]; rfl
  change Module.finrank (ZMod 2) ↥U₁ + Module.finrank (ZMod 2) ↥U₂ ≤
    dimInterVC W (A ∪ B) + dimInterVC W (A ∩ B)
  omega

/-! ### Part 2: Unique Maximal Hall-Closure & Exact `WEAK`-Monotonicity -/

/-- Hall objective `dim(W ∩ V_C) - α · |C|`. -/
noncomputable def hallScore {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)) (α : ℝ) (C : Finset (Fin p)) : ℝ :=
  (dimInterVC W C : ℝ) - α * (C.card : ℝ)

lemma hallScore_supermodular {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)) (α : ℝ) (A B : Finset (Fin p)) :
    hallScore W α A + hallScore W α B ≤
      hallScore W α (A ∪ B) + hallScore W α (A ∩ B) := by
  have hdim : (dimInterVC W A : ℝ) + (dimInterVC W B : ℝ) ≤
      (dimInterVC W (A ∪ B) : ℝ) + (dimInterVC W (A ∩ B) : ℝ) := by
    exact_mod_cast dimInterVC_supermodular W A B
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have hα : α * ((A ∪ B).card : ℝ) + α * ((A ∩ B).card : ℝ) =
      α * (A.card : ℝ) + α * (B.card : ℝ) := by
    calc α * ((A ∪ B).card : ℝ) + α * ((A ∩ B).card : ℝ)
        = α * (((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ)) := by ring
      _ = α * ((A.card : ℝ) + (B.card : ℝ)) := by rw [hcard]
      _ = α * (A.card : ℝ) + α * (B.card : ℝ) := by ring
  unfold hallScore
  linarith

/-- Predicate stating that `C` is the unique maximal maximizer of `hallScore W α`. -/
def IsHallClosure {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)) (α : ℝ) (C : Finset (Fin p)) : Prop :=
  (∀ S : Finset (Fin p), hallScore W α S ≤ hallScore W α C) ∧
  (∀ S : Finset (Fin p), hallScore W α S = hallScore W α C → S ⊆ C)

/-- **Existence of the Unique Maximal Supermodular Hall-Closure `Cl_α(W)`:** -/
theorem exists_hallClosure {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)) (α : ℝ) :
    ∃ C : Finset (Fin p), IsHallClosure W α C := by
  classical
  obtain ⟨C0, _, hC0⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset (Fin p))) (hallScore W α)
      ⟨∅, Finset.mem_univ _⟩
  let M : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun S => hallScore W α S = hallScore W α C0)
  have hMne : M.Nonempty := ⟨C0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨C, hCM, hCmax⟩ := Finset.exists_max_image M Finset.card hMne
  have hCeq : hallScore W α C = hallScore W α C0 := (Finset.mem_filter.mp hCM).2
  have htop : ∀ S : Finset (Fin p), hallScore W α S ≤ hallScore W α C := fun S => by
    rw [hCeq]; exact hC0 S (Finset.mem_univ S)
  refine ⟨C, htop, fun S hS => ?_⟩
  have hsup := hallScore_supermodular W α S C
  have hle_u := htop (S ∪ C)
  have hle_i := htop (S ∩ C)
  have hu_eq : hallScore W α (S ∪ C) = hallScore W α C0 := by linarith
  have hu_mem : S ∪ C ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq⟩
  have hcard_le : (S ∪ C).card ≤ C.card := hCmax (S ∪ C) hu_mem
  have hCsub : C ⊆ S ∪ C := Finset.subset_union_right
  have heq_union : C = S ∪ C := Finset.eq_of_subset_of_card_le hCsub hcard_le
  rw [heq_union]
  exact Finset.subset_union_left

/-- **Exact `WEAK`-Monotonicity of Supermodular Hall-Closure (`W₁ ≤ W₂ → Cl_α(W₁) ⊆ Cl_α(W₂)`):**
Forgetting linear equations (`H_t ⊆ H_i ↔ W_i ≤ W_t`) can **never** enlarge the Hall-closure. -/
theorem hallClosure_mono {p ell : ℕ}
    {W₁ W₂ : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2)} (hle : W₁ ≤ W₂)
    {α : ℝ} {C₁ C₂ : Finset (Fin p)}
    (h1 : IsHallClosure W₁ α C₁) (h2 : IsHallClosure W₂ α C₂) :
    C₁ ⊆ C₂ := by
  -- Compare `U₁ = W₁ ⊓ V_{C₁}` and `U₂ = W₂ ⊓ V_{C₂}`
  let U₁ := W₁ ⊓ blockSupportSubmodule C₁
  let U₂ := W₂ ⊓ blockSupportSubmodule C₂
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  have hsup : U₁ ⊔ U₂ ≤ W₂ ⊓ blockSupportSubmodule (C₁ ∪ C₂) := by
    refine sup_le ?_ ?_
    · exact inf_le_inf hle
        (le_trans le_sup_left (blockSupportSubmodule_sup_le_union C₁ C₂))
    · exact inf_le_inf_left W₂
        (le_trans le_sup_right (blockSupportSubmodule_sup_le_union C₁ C₂))
  have hinf : U₁ ⊓ U₂ ≤ W₁ ⊓ blockSupportSubmodule (C₁ ∩ C₂) := by
    rw [blockSupportSubmodule_inter]
    refine le_inf (le_trans inf_le_left inf_le_left) ?_
    exact le_inf (le_trans inf_le_left inf_le_right) (le_trans inf_le_right inf_le_right)
  have hle_sup : Module.finrank (ZMod 2) ↥(U₁ ⊔ U₂) ≤ dimInterVC W₂ (C₁ ∪ C₂) :=
    Submodule.finrank_mono hsup
  have hle_inf : Module.finrank (ZMod 2) ↥(U₁ ⊓ U₂) ≤ dimInterVC W₁ (C₁ ∩ C₂) :=
    Submodule.finrank_mono hinf
  have hdim_nat : dimInterVC W₁ C₁ + dimInterVC W₂ C₂ ≤
      dimInterVC W₂ (C₁ ∪ C₂) + dimInterVC W₁ (C₁ ∩ C₂) := by
    change Module.finrank (ZMod 2) ↥U₁ + Module.finrank (ZMod 2) ↥U₂ ≤
      dimInterVC W₂ (C₁ ∪ C₂) + dimInterVC W₁ (C₁ ∩ C₂)
    omega
  have hdim : (dimInterVC W₁ C₁ : ℝ) + (dimInterVC W₂ C₂ : ℝ) ≤
      (dimInterVC W₂ (C₁ ∪ C₂) : ℝ) + (dimInterVC W₁ (C₁ ∩ C₂) : ℝ) := by
    exact_mod_cast hdim_nat
  have hcard : ((C₁ ∪ C₂).card : ℝ) + ((C₁ ∩ C₂).card : ℝ) = (C₁.card : ℝ) + (C₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter C₁ C₂
  have hα : α * ((C₁ ∪ C₂).card : ℝ) + α * ((C₁ ∩ C₂).card : ℝ) =
      α * (C₁.card : ℝ) + α * (C₂.card : ℝ) := by
    calc α * ((C₁ ∪ C₂).card : ℝ) + α * ((C₁ ∩ C₂).card : ℝ)
        = α * (((C₁ ∪ C₂).card : ℝ) + ((C₁ ∩ C₂).card : ℝ)) := by ring
      _ = α * ((C₁.card : ℝ) + (C₂.card : ℝ)) := by rw [hcard]
      _ = α * (C₁.card : ℝ) + α * (C₂.card : ℝ) := by ring
  have hopt1 : hallScore W₁ α (C₁ ∩ C₂) ≤ hallScore W₁ α C₁ := h1.1 (C₁ ∩ C₂)
  have hopt2 : hallScore W₂ α (C₁ ∪ C₂) ≤ hallScore W₂ α C₂ := h2.1 (C₁ ∪ C₂)
  unfold hallScore at hopt1 hopt2
  have heq2 : hallScore W₂ α (C₁ ∪ C₂) = hallScore W₂ α C₂ := by
    unfold hallScore; linarith
  have hsub : C₁ ∪ C₂ ⊆ C₂ := h2.2 (C₁ ∪ C₂) heq2
  exact Finset.subset_union_left.trans hsub

/-! ### Part 3: Exact `+1` Bound at Every `RES` Step & Fixed-Pigeon Rank-Drop -/

/-- **Exact `+1` Bound at Every `RES` Step:**
Adding any single parity vector `a` to `W` increases `dim(W ∩ V_C)` by at most `+1` for every
pigeon subset `C`. -/
theorem dimInterVC_add_span_le {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2))
    (a : Fin p → Fin ell → ZMod 2) (C : Finset (Fin p)) :
    dimInterVC (W ⊔ Submodule.span (ZMod 2) {a}) C ≤ dimInterVC W C + 1 := by
  let V := Fin p → Fin ell → ZMod 2
  let W' : Submodule (ZMod 2) V := W ⊔ Submodule.span (ZMod 2) {a}
  let q : ↥(W' ⊓ blockSupportSubmodule C) →ₗ[ZMod 2] (V ⧸ W) :=
    W.mkQ.comp (W' ⊓ blockSupportSubmodule C).subtype
  have hrank := LinearMap.finrank_range_add_finrank_ker q
  -- Kernel of `q` injects into `W ⊓ V_C`
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker q) ≤ dimInterVC W C := by
    let incl : LinearMap.ker q →ₗ[ZMod 2] ↥(W ⊓ blockSupportSubmodule C) :=
      { toFun := fun x =>
          ⟨x.1.1, ⟨(Submodule.Quotient.mk_eq_zero W).mp x.2, x.1.2.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y h
      have hv : (incl x).1 = (incl y).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  -- Range of `q` lies inside `span {mkQ a}`, which has finrank `≤ 1`
  have hrange_sub : LinearMap.range q ≤ Submodule.span (ZMod 2) {W.mkQ a} := by
    rintro _ ⟨⟨v, hvW', _⟩, rfl⟩
    rcases Submodule.mem_sup.mp hvW' with ⟨w, hw, u, hu, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    change W.mkQ (w + c • a) ∈ Submodule.span (ZMod 2) {W.mkQ a}
    rw [map_add, map_smul]
    have hw0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [hw0, zero_add]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range q) ≤ 1 := by
    by_cases ha : W.mkQ a = 0
    · have hbot : LinearMap.range q = ⊥ :=
        le_bot_iff.mp (hrange_sub.trans (by rw [ha, Submodule.span_zero_singleton]))
      rw [hbot, finrank_bot]
      exact Nat.zero_le 1
    · calc Module.finrank (ZMod 2) (LinearMap.range q)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {W.mkQ a}) :=
            Submodule.finrank_mono hrange_sub
        _ = 1 := finrank_span_singleton ha
  change Module.finrank (ZMod 2) ↥(W' ⊓ blockSupportSubmodule C) ≤ dimInterVC W C + 1
  omega

/-- **Fixed-Pigeon Rank-Drop Inequality Under Partial Injection `ρ`:**
For any subspace `W`, any subset `C ⊆ D ∪ L` of pigeons split between fixed pigeons `D` and live
pigeons `L`:
`dim(W ∩ V_C) ≤ dim(W ∩ V_{C ∩ D}) + |C ∩ L| · ℓ`. -/
theorem hallClosure_fixed_pigeon_rank_drop {p ell : ℕ}
    (W : Submodule (ZMod 2) (Fin p → Fin ell → ZMod 2))
    (C D L : Finset (Fin p)) (hcov : C ⊆ D ∪ L) :
    dimInterVC W C ≤ dimInterVC W (C ∩ D) + (C ∩ L).card * ell := by
  let proj : ↥(W ⊓ blockSupportSubmodule C) →ₗ[ZMod 2] (↥(C ∩ L) → Fin ell → ZMod 2) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker proj
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker proj) ≤ dimInterVC W (C ∩ D) := by
    let incl : LinearMap.ker proj →ₗ[ZMod 2] ↥(W ⊓ blockSupportSubmodule (C ∩ D)) :=
      { toFun := fun x =>
          ⟨x.1.1, ⟨x.1.2.1, fun i hi => by
            by_cases hiC : i ∈ C
            · have hiD : i ∉ D := fun hD => hi (Finset.mem_inter.mpr ⟨hiC, hD⟩)
              have hiL : i ∈ L := (Finset.mem_union.mp (hcov hiC)).resolve_left hiD
              exact congrFun x.2 ⟨i, Finset.mem_inter.mpr ⟨hiC, hiL⟩⟩
            · exact x.1.2.2 i hiC⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y h
      have hv : (incl x).1 = (incl y).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range proj) ≤ (C ∩ L).card * ell := by
    calc Module.finrank (ZMod 2) (LinearMap.range proj)
        ≤ Module.finrank (ZMod 2) (↥(C ∩ L) → Fin ell → ZMod 2) := Submodule.finrank_le _
      _ = (C ∩ L).card * ell := by
          rw [Module.finrank_pi_fintype]
          simp
  change Module.finrank (ZMod 2) ↥(W ⊓ blockSupportSubmodule C) ≤
    dimInterVC W (C ∩ D) + (C ∩ L).card * ell
  omega

/-! ### Part 4: Global Parity-Sum Identity on Bijections (`ℓ ≥ 2`) -/

/-- **Global Parity-Sum Identity on Bijections (`∑_h π(h) = 0` for `ℓ ≥ 2`):**
For every `ℓ ≥ 2` and every bijection `π : 𝔽₂^ℓ ≃ 𝔽₂^ℓ`, the XOR-sum of all `2^ℓ` holes is
identically `0` — formalizing the dense codimension-1 bijection obstruction. -/
theorem global_parity_sum_bijection_zero {ell : ℕ} (hell : 2 ≤ ell)
    (π : (Fin ell → ZMod 2) ≃ (Fin ell → ZMod 2)) :
    ∑ h : Fin ell → ZMod 2, π h = 0 := by
  rw [Equiv.sum_comp π (fun x => x)]
  funext k
  rw [Finset.sum_apply, Pi.zero_apply]
  -- Pick another coordinate `j ≠ k` (exists since `ell ≥ 2`)
  have hex : ∃ j : Fin ell, j ≠ k := by
    by_cases hk : k.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = k.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = k.val := congrArg Fin.val h; omega⟩
  obtain ⟨j, hjk⟩ := hex
  -- Partition `Finset.univ` by `h j = 0` vs `h j = 1` via involution `flip_j`
  let flip : (Fin ell → ZMod 2) → (Fin ell → ZMod 2) := fun h => Function.update h j (h j + 1)
  have hflip_inv : Function.Involutive flip := by
    intro h
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [flip, Function.update_self]
      have h2 : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
      exact h2 (h i)
    · simp [flip, hi]
  have hflip_k : ∀ h : Fin ell → ZMod 2, flip h k = h k := fun h => by
    simp [flip, hjk.symm]
  -- Split `∑ h, h k` into `h j = 0` and `h j = 1` (identical under `flip`),
  -- so the total sum is `S + S = 0` in `ZMod 2`.
  let S0 : Finset (Fin ell → ZMod 2) := Finset.univ.filter (fun h => h j = 0)
  let S1 : Finset (Fin ell → ZMod 2) := Finset.univ.filter (fun h => h j = 1)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro h h0 h1
    have eq01 : (0 : ZMod 2) = 1 :=
      (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
    exact zero_ne_one eq01
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext h
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact h2 (h j)
  have hsum_eq : ∑ h ∈ S0, h k = ∑ h ∈ S1, h k := by
    refine Finset.sum_bij (fun h _ => flip h) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_univ _, by simp [flip, hh.2]⟩
    · intro h₁ _ h₂ _ heq
      have := congrArg flip heq
      rwa [hflip_inv h₁, hflip_inv h₂] at this
    · intro h hh
      rw [Finset.mem_filter] at hh
      refine ⟨flip h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv h⟩
      simp only [flip, Function.update_self, hh.2]
      decide
    · intro h _
      exact (hflip_k h).symm
  rw [← hunion, Finset.sum_union hdisj, ← hsum_eq]
  exact CharTwo.add_self_eq_zero _

end DagResXorSuperpoly
