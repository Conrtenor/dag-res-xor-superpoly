/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Characteristic-2 Vandermonde–Reed–Muller Code & Exact Capped Subspace-Promotion Bound

Formalizes Pillars 1–3 of our independent superpolynomial size lower bound for Unrestricted
General `DAG Res(⊕)` on `BPHP`:

1. **Pillar 1 (Char-2 Vandermonde–RM Code & Moore-Matrix Reduction):**
   Over `K = GaloisField 2 N` (`N ≥ W + d`, `k = N - (W + d)`), with an `𝔽₂`-linear injection
   `λ : (Fin N → ZMod 2) → K`, every generator `m(x) * λ(x)^j` (`deg m ≤ W`, `j < 2^k`) reduces
   via the invertible `k × k` Moore matrix `(α_i^{2^a})` into
   `S = span_K { m₂(x_{k..N-1}) * λ(x)^j : deg m₂ ≤ W, j < 2^k }`, yielding
   `finrank K V ≥ 2^k * ∑ t < d, choose (W + d) t` for `V = S^⊥`.
2. **Pillar 2 (Halving Reduction, Vandermonde Invariance & Exact Point-Promotion Theorem):**
   Any `B ⊆ 𝔽₂^N` whose Capped `(1 - 2^{-d})`-Promotion closure (codim `≤ W`) is all of `𝔽₂^N`
   satisfies `2^(N - (W + d)) * (∑ t < d, choose (W + d) t) ≤ B.card`.
3. **Pillar 3 (Lifted-Hamming-Ball Subspace-Seed Lemma):**
   If `E₁, ..., E_K ⊆ 𝔽₂^N` are affine subspaces of codim `≥ r` (`r ≤ W`, `W + d ≤ N`) whose
   Capped `(1 - 2^{-d})`-Promotion closure (codim `≤ W`) is all of `𝔽₂^N`, then
   `∑ t < d, choose (W + d) t ≤ K * ∑ t < d, choose (W - r + d) t`.
-/

namespace DagResXorSuperpoly

open scoped BigOperators

section CharTwoHelper

variable {K : Type*} [Field K] [CharP K 2]

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma vec_add_self {N : ℕ} (v : Fin N → ZMod 2) : v + v = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (v i)

/-- Canonical embedding of `ZMod 2` into any field `K` of characteristic `2`. -/
def z2K (b : ZMod 2) : K := if b = 0 then 0 else 1

omit [CharP K 2] in
lemma z2K_zero : (z2K (0 : ZMod 2) : K) = 0 := by simp [z2K]

omit [CharP K 2] in
lemma z2K_one : (z2K (1 : ZMod 2) : K) = 1 := by simp [z2K]

lemma z2K_add (a b : ZMod 2) : (z2K (a + b) : K) = z2K a + z2K b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [z2K, h11, CharTwo.add_self_eq_zero]

omit [CharP K 2] in
lemma z2K_mul (a b : ZMod 2) : (z2K (a * b) : K) = z2K a * z2K b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [z2K]

omit [CharP K 2] in
lemma z2K_sq (a : ZMod 2) : (z2K a : K) * z2K a = z2K a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [z2K]

omit [CharP K 2] in
lemma z2K_pow_pos (a : ZMod 2) {m : ℕ} (hm : 0 < m) : (z2K a : K) ^ m = z2K a := by
  rcases zmod2_cases a with rfl | rfl
  · simp [z2K, zero_pow (Nat.ne_of_gt hm)]
  · simp [z2K]

lemma z2K_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (z2K (∑ i ∈ s, f i) : K) = ∑ i ∈ s, z2K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z2K_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, z2K_add, ih, Finset.sum_insert ha]

lemma sum_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → K) (a : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ a) = ∑ i ∈ s, (f i) ^ (2 ^ a) := by
  have hsq : ∀ g : ι → K, (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
    intro g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx iht =>
      rw [Finset.sum_insert hx, add_pow_two, show (2 : K) = 0 from CharTwo.two_eq_zero,
        zero_mul, zero_mul, add_zero, iht, Finset.sum_insert hx]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih, hsq]
    congr 1; ext i; rw [← pow_mul]

/-- The `𝔽₂`-linear map `λ_α(x) = ∑ i, z2K (x i) * α i` from `𝔽₂^N` into `K`. -/
def lamFn {N : ℕ} (α : Fin N → K) (x : Fin N → ZMod 2) : K :=
  ∑ i : Fin N, z2K (x i) * α i

lemma lamFn_pow_two_pow {N : ℕ} (α : Fin N → K) (x : Fin N → ZMod 2) (a : ℕ) :
    (lamFn α x) ^ (2 ^ a) = ∑ i : Fin N, z2K (x i) * (α i) ^ (2 ^ a) := by
  unfold lamFn
  rw [sum_pow_two_pow]
  congr 1; ext i
  rw [mul_pow, z2K_pow_pos (x i) (by positivity)]

/-- Monomial function `∏ i ∈ I, z2K (x i)` on `𝔽₂^N` with values in `K`. -/
def monFn {N : ℕ} (I : Finset (Fin N)) (x : Fin N → ZMod 2) : K :=
  ∏ i ∈ I, z2K (x i)

omit [CharP K 2] in
lemma monFn_insert {N : ℕ} (i : Fin N) (I : Finset (Fin N)) (x : Fin N → ZMod 2) :
    (z2K (x i) : K) * monFn I x = monFn (insert i I) x := by
  classical
  by_cases hi : i ∈ I
  · rw [Finset.insert_eq_of_mem hi]
    unfold monFn
    rw [← Finset.mul_prod_erase I _ hi, ← mul_assoc, z2K_sq]
  · unfold monFn
    rw [Finset.prod_insert hi]

omit [CharP K 2] in
lemma monFn_empty {N : ℕ} (x : Fin N → ZMod 2) : (monFn (∅ : Finset (Fin N)) x : K) = 1 := by
  simp [monFn]

/-- **Moore Matrix Invertibility (10-line linearized-polynomial root count):**
If `lamFn α` is injective on `𝔽₂^N`, then for any `k ≤ N` the `k × k` Moore matrix
`M a i = (α ⟨i, _⟩)^(2^a)` has nonzero determinant over `K`. -/
lemma mooreMatrix_det_ne_zero {N k : ℕ} (hk : k ≤ N) (α : Fin N → K)
    (hinj : Function.Injective (lamFn α)) :
    (Matrix.of fun a i : Fin k => (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ a.1)).det ≠ 0 := by
  classical
  set M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun a i : Fin k => (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ a.1)
  intro hdet
  -- Since `det M = 0`, `M.transpose` has a nonzero kernel vector `c : Fin k → K`.
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  -- Build linearized polynomial `P(X) = ∑ a, c a * X^(2^a)`.
  let P : Polynomial K := ∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ (2 ^ a.1)
  -- `P ≠ 0` because `c ≠ 0` and the exponents `2^a` are distinct.
  have hPne : P ≠ 0 := by
    have ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k, c a₀ ≠ 0 := Function.ne_iff.mp hc0
    intro hP0
    have hcoeff : P.coeff (2 ^ a₀.1) = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcalc : P.coeff (2 ^ a₀.1) = c a₀ := by
      have hsum : P.coeff (2 ^ a₀.1) =
          ∑ a : Fin k, (Polynomial.C (c a) * Polynomial.X ^ (2 ^ a.1)).coeff (2 ^ a₀.1) := by
        simp [P]
      rw [hsum, Finset.sum_eq_single a₀]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro a _ ha
        have hne : (2 : ℕ) ^ a₀.1 ≠ 2 ^ a.1 := fun h =>
          ha (Fin.ext ((Nat.pow_right_injective (by norm_num : 2 ≤ 2) h).symm))
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    exact ha₀ (hcalc.symm.trans hcoeff)
  -- `P.natDegree < 2^k`.
  have hdeg : P.natDegree < 2 ^ k := by
    have hsum_deg : ∀ s : Finset (Fin k),
        (∑ a ∈ s, Polynomial.C (c a) * Polynomial.X ^ (2 ^ a.1)).natDegree < 2 ^ k := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ih)
        calc (Polynomial.C (c a) * Polynomial.X ^ (2 ^ a.1)).natDegree
            ≤ (Polynomial.C (c a)).natDegree + (Polynomial.X ^ (2 ^ a.1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 2 ^ a.1 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0
          _ = 2 ^ a.1 := zero_add _
          _ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) a.2
    exact hsum_deg Finset.univ
  -- Every `y : Fin k → ZMod 2` gives a distinct root `z y = ∑ i, z2K (y i) * α i` of `P`.
  let z : (Fin k → ZMod 2) → K :=
    fun y => ∑ i : Fin k, z2K (y i) * α ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hzinj : Function.Injective z := by
    intro y₁ y₂ hy
    let pad : (Fin k → ZMod 2) → (Fin N → ZMod 2) :=
      fun y j => if h : j.1 < k then y ⟨j.1, h⟩ else 0
    have hlam : lamFn α (pad y₁) = lamFn α (pad y₂) := by
      have hpad : ∀ y, lamFn α (pad y) = z y := fun y => by
        unfold lamFn z
        rw [← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter (fun j : Fin N => j.1 < k)))]
        · refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun j hj => by simp [pad, (Finset.mem_filter.mp hj).2])
        · intro j _ hj
          have hnk : ¬ j.1 < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [pad, hnk, z2K_zero]
      rw [hpad y₁, hpad y₂, hy]
    have hpeq := hinj hlam
    funext i
    have hi := congrFun hpeq ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    simpa only [pad, i.2, dite_true] using hi
  have hzroot : ∀ y : Fin k → ZMod 2, P.eval (z y) = 0 := by
    intro y
    have hev : P.eval (z y) = ∑ a : Fin k, c a * (z y) ^ (2 ^ a.1) := by
      change (Polynomial.evalRingHom (z y)) P = _
      simp [P]
    rw [hev]
    have hzp : ∀ a : Fin k, (z y) ^ (2 ^ a.1) =
        ∑ i : Fin k, z2K (y i) * (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ a.1) := fun a => by
      unfold z
      rw [sum_pow_two_pow]
      congr 1; ext i
      rw [mul_pow, z2K_pow_pos (y i) (by positivity)]
    simp_rw [hzp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hrow : ∑ a : Fin k, M a i * c a = 0 := by
      have hi := congrFun hMc i
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hi
    calc ∑ a : Fin k, c a * (z2K (y i) * (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ a.1))
        = z2K (y i) * ∑ a : Fin k, M a i * c a := by
            rw [Finset.mul_sum]
            congr 1; ext a; simp only [M, Matrix.of_apply]; ring
      _ = 0 := by rw [hrow, mul_zero]
  -- Contradiction: `|image z| = 2^k` distinct roots, but `P.roots.toFinset.card < 2^k`.
  have hsub : (Finset.univ.image z) ⊆ P.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    exact hzroot y
  have hcard1 : (Finset.univ.image z).card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
  have hle : 2 ^ k ≤ P.natDegree := by
    rw [← hcard1]
    exact le_trans (Finset.card_le_card hsub) hcard2
  omega

/-- **Moore-Matrix Coordinate & Frobenius Reduction Identities:**
For `k ≤ N` and injective `lamFn α`, every `x_i` (`i < k`) and `λ(x)^(2^k)` can be written as
`K`-linear combinations of `{λ(x)^(2^a) : a < k}` and `{x_r : r ≥ k}`. -/
lemma moore_identities {N k : ℕ} (hk : k ≤ N) (α : Fin N → K)
    (hinj : Function.Injective (lamFn α)) :
    (∃ (c : Fin k → Fin k → K) (d : Fin k → Fin N → K),
      (∀ i r, r.1 < k → d i r = 0) ∧
      ∀ (i : Fin k) (x : Fin N → ZMod 2),
        z2K (x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
          (∑ a : Fin k, c i a * (lamFn α x) ^ (2 ^ a.1)) +
          ∑ r : Fin N, d i r * z2K (x r)) ∧
    (∃ (β : Fin k → K) (γ : Fin N → K),
      (∀ r, r.1 < k → γ r = 0) ∧
      ∀ (x : Fin N → ZMod 2),
        (lamFn α x) ^ (2 ^ k) =
          (∑ a : Fin k, β a * (lamFn α x) ^ (2 ^ a.1)) +
          ∑ r : Fin N, γ r * z2K (x r)) := by
  classical
  set M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun a i : Fin k => (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ a.1)
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (mooreMatrix_det_ne_zero hk α hinj)
  let Minv : Matrix (Fin k) (Fin k) K := M⁻¹
  have hMinv : Minv * M = 1 := Matrix.nonsing_inv_mul M hdet
  -- Define `c i a = Minv i a` and `d i r = if r < k then 0 else ∑ a, Minv i a * (α r)^(2^a)`.
  let c : Fin k → Fin k → K := fun i a => Minv i a
  let d : Fin k → Fin N → K := fun i r =>
    if r.1 < k then 0 else ∑ a : Fin k, Minv i a * (α r) ^ (2 ^ a.1)
  have hd0 : ∀ i r, r.1 < k → d i r = 0 := fun i r hr => by simp [d, hr]
  have hxi : ∀ (i : Fin k) (x : Fin N → ZMod 2),
      z2K (x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
        (∑ a : Fin k, c i a * (lamFn α x) ^ (2 ^ a.1)) +
        ∑ r : Fin N, d i r * z2K (x r) := by
    intro i x
    -- Expand `∑ a, Minv i a * lamFn α x ^ (2^a)` splitting `r < k` and `r ≥ k`.
    have hexp : ∑ a : Fin k, c i a * (lamFn α x) ^ (2 ^ a.1) =
        ∑ r : Fin N, (∑ a : Fin k, Minv i a * (α r) ^ (2 ^ a.1)) * z2K (x r) := by
      simp_rw [lamFn_pow_two_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; ext r
      rw [Finset.sum_mul]
      congr 1; ext a; simp [c]; ring
    rw [hexp, ← Finset.sum_add_distrib]
    -- For `r ≥ k`, the two sums cancel in char 2; for `r < k`, `(Minv * M) i r = δ_{i,r}`!
    have hterm : ∀ r : Fin N,
        (∑ a : Fin k, Minv i a * (α r) ^ (2 ^ a.1)) * z2K (x r) + d i r * z2K (x r) =
        if r.1 = i.1 then z2K (x r) else 0 := by
      intro r
      by_cases hr : r.1 < k
      · simp only [d, hr, ite_true, zero_mul, add_zero]
        have hmul : ∑ a : Fin k, Minv i a * (α r) ^ (2 ^ a.1) =
            (Minv * M) i ⟨r.1, hr⟩ := by
          rw [Matrix.mul_apply]; rfl
        rw [hmul, hMinv, Matrix.one_apply]
        split_ifs with h1 h2 h2
        · exact one_mul _
        · exact absurd (by simpa [Fin.ext_iff] using h1.symm) h2
        · exact absurd (Fin.ext h2.symm) h1
        · exact zero_mul _
      · have hne : r.1 ≠ i.1 := fun h => hr (h ▸ i.2)
        simp only [d, hr, ite_false, hne, ite_false]
        exact CharTwo.add_self_eq_zero _
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hk⟩]
    · simp
    · intro r _ hr
      have hne : r.1 ≠ i.1 := fun h => hr (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now substitute `hxi` into `λ(x)^(2^k) = ∑ j, z2K (x j) * (α j)^(2^k)`.
  let β : Fin k → K := fun a =>
    ∑ i : Fin k, (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ k) * c i a
  let γ : Fin N → K := fun r =>
    if r.1 < k then 0 else
      (α r) ^ (2 ^ k) + ∑ i : Fin k, (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ k) * d i r
  have hγ0 : ∀ r, r.1 < k → γ r = 0 := fun r hr => by simp [γ, hr]
  refine ⟨⟨c, d, hd0, hxi⟩, ⟨β, γ, hγ0, fun x => ?_⟩⟩
  rw [lamFn_pow_two_pow]
  -- Split `Fin N` into `r < k` and `r ≥ k`.
  have hsplit : ∑ j : Fin N, z2K (x j) * (α j) ^ (2 ^ k) =
      (∑ i : Fin k, z2K (x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) *
        (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ k)) +
      ∑ r : Fin N, (if r.1 < k then (0 : K) else (α r) ^ (2 ^ k)) * z2K (x r) := by
    have h1 : ∑ i : Fin k, z2K (x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) *
          (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ k) =
        ∑ r : Fin N, if r.1 < k then z2K (x r) * (α r) ^ (2 ^ k) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, ← Finset.sum_add_distrib]
    congr 1; ext r
    by_cases hr : r.1 < k <;> simp [hr, mul_comm]
  rw [hsplit]
  simp_rw [hxi, add_mul, Finset.sum_add_distrib]
  -- First sum matches `∑ a, β a * lamFn α x ^ (2^a)`; second matches `∑ r, γ r * z2K (x r)`.
  have hpart1 : ∑ i : Fin k, (∑ a : Fin k, c i a * (lamFn α x) ^ (2 ^ a.1)) *
        (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ k) =
      ∑ a : Fin k, β a * (lamFn α x) ^ (2 ^ a.1) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext a
    simp only [β, Finset.sum_mul]
    congr 1; ext i; ring
  have hpart2 : (∑ i : Fin k, (∑ r : Fin N, d i r * z2K (x r)) *
        (α ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ (2 ^ k)) +
      (∑ r : Fin N, (if r.1 < k then (0 : K) else (α r) ^ (2 ^ k)) * z2K (x r)) =
      ∑ r : Fin N, γ r * z2K (x r) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    congr 1; ext r
    by_cases hr : r.1 < k
    · simp [γ, hr, hd0 _ r hr]
    · simp only [γ, hr, ite_false, add_mul]
      rw [add_comm]
      congr 1
      rw [Finset.sum_mul]
      congr 1; ext i; ring
  rw [add_assoc, hpart1, hpart2]

/-- The reduced spanning set `S` of `m₂(x_{k..N-1}) * λ(x)^j` (`deg m₂ ≤ W`, `j < 2^k`). -/
def reducedSpace {N : ℕ} (W k : ℕ) (α : Fin N → K) :
    Submodule K ((Fin N → ZMod 2) → K) :=
  Submodule.span K
    { f | ∃ (I : Finset (Fin N)) (j : Fin (2 ^ k)),
      (∀ r ∈ I, k ≤ r.1) ∧ I.card ≤ W ∧ f = fun x => monFn I x * (lamFn α x) ^ j.1 }

omit [CharP K 2] in
/-- **Upper bound on `finrank K (reducedSpace W k α)`:**
`finrank K S ≤ 2^k * ∑ s ≤ W, choose (N - k) s`. -/
lemma finrank_reducedSpace_le {N : ℕ} (W k : ℕ) (hk : k ≤ N) (α : Fin N → K) :
    Module.finrank K (reducedSpace W k α) ≤
      2 ^ k * ∑ s ∈ Finset.range (W + 1), Nat.choose (N - k) s := by
  classical
  let High : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => k ≤ r.1)
  have hHigh : High.card = N - k := by
    have hbij : High.card = (Finset.univ : Finset (Fin (N - k))).card := by
      refine Finset.card_bij (fun r hr => ⟨r.1 - k, by
          have := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hv : r₁.1 - k = r₂.1 - k := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨k + i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by simp)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  let idxSet : Finset (Finset (Fin N) × Fin (2 ^ k)) :=
    (High.powerset.filter (fun I => I.card ≤ W)) ×ˢ Finset.univ
  let genFn : Finset (Fin N) × Fin (2 ^ k) → ((Fin N → ZMod 2) → K) :=
    fun p x => monFn p.1 x * (lamFn α x) ^ p.2.1
  have hgen : reducedSpace W k α = Submodule.span K (idxSet.image genFn : Set _) := by
    unfold reducedSpace
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, idxSet,
      Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, and_true,
      High, Finset.subset_iff, genFn]
    constructor
    · rintro ⟨I, j, hI, hcard, rfl⟩
      exact ⟨(I, j), ⟨fun r hr => ⟨trivial, hI r hr⟩, hcard⟩, rfl⟩
    · rintro ⟨⟨I, j⟩, ⟨hI, hcard⟩, rfl⟩
      exact ⟨I, j, fun r hr => (hI hr).2, hcard, rfl⟩
  rw [hgen]
  have hle1 : Module.finrank K
      (Submodule.span K (↑(idxSet.image genFn) : Set ((Fin N → ZMod 2) → K))) ≤
      (idxSet.image genFn).card := by
    let Sset : Set ((Fin N → ZMod 2) → K) := ↑(idxSet.image genFn)
    calc Module.finrank K (Submodule.span K Sset)
        ≤ Sset.toFinset.card := finrank_span_le_card Sset
      _ = (idxSet.image genFn).card := by simp [Sset]
  have hle2 : (idxSet.image genFn).card ≤ idxSet.card := Finset.card_image_le
  have hidx_card : idxSet.card = 2 ^ k * ∑ s ∈ Finset.range (W + 1), Nat.choose (N - k) s := by
    simp only [idxSet, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm]
    congr 1
    -- Partition `High.powerset.filter (·.card ≤ W)` by `I.card`.
    have hpart : High.powerset.filter (fun I => I.card ≤ W) =
        (Finset.range (W + 1)).biUnion (fun s => High.powersetCard s) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hle⟩
        exact ⟨I.card, by omega, hsub, rfl⟩
      · rintro ⟨s, hs, hsub, hcard⟩
        exact ⟨hsub, by omega⟩
    rw [hpart, Finset.card_biUnion]
    · simp only [Finset.card_powersetCard, hHigh]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  omega

/-- **Constructive Reduction Theorem (`monomial_mul_pow_mem_reducedSpace`):**
Every `monFn I x * (λ x)^t` with `I.card + t / 2^k ≤ W` lies in `reducedSpace W k α`. -/
lemma monFn_mul_pow_mem_reducedSpace {N W k : ℕ} (hk : k ≤ N) (α : Fin N → K)
    (hinj : Function.Injective (lamFn α))
    (I : Finset (Fin N)) (t : ℕ) (hWt : I.card + t / 2 ^ k ≤ W) :
    (fun x => monFn I x * (lamFn α x) ^ t) ∈ reducedSpace W k α := by
  classical
  obtain ⟨⟨c, d, hd0, hxi⟩, ⟨β, γ, hγ0, hlam2k⟩⟩ := moore_identities hk α hinj
  -- Step 1: High-variable monomials `I₂` (all `r ∈ I₂` have `k ≤ r`) by strong induction on `t`.
  have hstep1 : ∀ t : ℕ, ∀ I₂ : Finset (Fin N),
      (∀ r ∈ I₂, k ≤ r.1) → I₂.card + t / 2 ^ k ≤ W →
      (fun x => monFn I₂ x * (lamFn α x) ^ t) ∈ reducedSpace W k α := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro I₂ hI₂ hle
      by_cases ht : t < 2 ^ k
      · exact Submodule.subset_span ⟨I₂, ⟨t, ht⟩, hI₂, by
          have : t / 2 ^ k = 0 := Nat.div_eq_of_lt ht
          omega, rfl⟩
      · have hge : 2 ^ k ≤ t := Nat.le_of_not_lt ht
        set u := t - 2 ^ k
        have htu : t = 2 ^ k + u := by omega
        have heq : (fun x => monFn I₂ x * (lamFn α x) ^ t) =
            (∑ a : Fin k, β a • (fun x => monFn I₂ x * (lamFn α x) ^ (u + 2 ^ a.1))) +
            ∑ r : Fin N, γ r • (fun x => monFn (insert r I₂) x * (lamFn α x) ^ u) := by
          funext x
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [htu, pow_add, hlam2k x, add_mul, mul_add, Finset.sum_mul, Finset.sum_mul,
            Finset.mul_sum, Finset.mul_sum]
          congr 1
          · congr 1; ext a; rw [pow_add]; ring
          · congr 1; ext r; rw [← monFn_insert]; ring
        rw [heq]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_)
          (Submodule.sum_mem _ fun r _ => ?_)
        · refine Submodule.smul_mem _ _ (ih (u + 2 ^ a.1) ?_ I₂ hI₂ ?_)
          · have : 2 ^ a.1 < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) a.2
            omega
          · have hlt : u + 2 ^ a.1 < t := by
              have : 2 ^ a.1 < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) a.2
              omega
            have hdiv : (u + 2 ^ a.1) / 2 ^ k ≤ t / 2 ^ k := Nat.div_le_div_right (le_of_lt hlt)
            omega
        · by_cases hr : r.1 < k
          · rw [hγ0 r hr, zero_smul]; exact Submodule.zero_mem _
          · refine Submodule.smul_mem _ _ (ih u (by have := Nat.two_pow_pos k; omega)
              (insert r I₂) ?_ ?_)
            · intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · omega
              · exact hI₂ j hj2
            · have hcard : (insert r I₂).card ≤ I₂.card + 1 := Finset.card_insert_le _ _
              have hdiv : u / 2 ^ k + 1 = t / 2 ^ k := by
                have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
                rw [htu, add_comm (2 ^ k) u, Nat.add_div_right u hpos]
              omega
  -- Step 2: General `I = I₁ ∪ I₂` by induction on `e = |{r ∈ I | r < k}|`.
  have hstep2 : ∀ e : ℕ, ∀ I : Finset (Fin N), ∀ t : ℕ,
      (I.filter (fun r : Fin N => r.1 < k)).card = e →
      I.card + t / 2 ^ k ≤ W →
      (fun x => monFn I x * (lamFn α x) ^ t) ∈ reducedSpace W k α := by
    intro e
    induction e with
    | zero =>
      intro I t h0 hle
      refine hstep1 t I (fun r hr => ?_) hle
      by_contra hlt
      push Not at hlt
      have hmem : r ∈ I.filter (fun j : Fin N => j.1 < k) := Finset.mem_filter.mpr ⟨hr, hlt⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty _ hmem
    | succ e ih =>
      intro I t he hle
      have hne : (I.filter (fun r : Fin N => r.1 < k)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne
      have hi₀I : i₀ ∈ I := (Finset.mem_filter.mp hi₀).1
      have hi₀k : i₀.1 < k := (Finset.mem_filter.mp hi₀).2
      let I' := I.erase i₀
      have hI'_card : I'.card + 1 = I.card := by
        rw [Finset.card_erase_of_mem hi₀I]
        have : 1 ≤ I.card := Finset.one_le_card.mpr ⟨i₀, hi₀I⟩
        omega
      have hI'_filt : (I'.filter (fun r : Fin N => r.1 < k)).card = e := by
        have hfeq : I'.filter (fun r : Fin N => r.1 < k) =
            (I.filter (fun r : Fin N => r.1 < k)).erase i₀ := by
          ext r; simp only [I', Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_of_mem hi₀, he]; omega
      have heq : (fun x => monFn I x * (lamFn α x) ^ t) =
          (∑ a : Fin k, c ⟨i₀.1, hi₀k⟩ a •
            (fun x => monFn I' x * (lamFn α x) ^ (t + 2 ^ a.1))) +
          ∑ r : Fin N, d ⟨i₀.1, hi₀k⟩ r •
            (fun x => monFn (insert r I') x * (lamFn α x) ^ t) := by
        funext x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hmon : (monFn I x : K) = z2K (x i₀) * monFn I' x := by
          rw [monFn_insert, Finset.insert_erase hi₀I]
        rw [hmon, hxi ⟨i₀.1, hi₀k⟩ x, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul, Finset.sum_mul]
        congr 1
        · congr 1; ext a; rw [pow_add]; ring
        · congr 1; ext r; rw [← monFn_insert]; ring
      rw [heq]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_)
        (Submodule.sum_mem _ fun r _ => ?_)
      · refine Submodule.smul_mem _ _ (ih I' (t + 2 ^ a.1) hI'_filt ?_)
        have hdiv : (t + 2 ^ a.1) / 2 ^ k ≤ t / 2 ^ k + 1 := by
          have hpos : 0 < 2 ^ k := by positivity
          have hlt : 2 ^ a.1 < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) a.2
          have hle' : t + 2 ^ a.1 ≤ t + 2 ^ k := by omega
          calc (t + 2 ^ a.1) / 2 ^ k ≤ (t + 2 ^ k) / 2 ^ k := Nat.div_le_div_right hle'
            _ = t / 2 ^ k + 1 := Nat.add_div_right t hpos
        omega
      · by_cases hr : r.1 < k
        · rw [hd0 _ r hr, zero_smul]; exact Submodule.zero_mem _
        · have hfilt : ((insert r I').filter (fun j : Fin N => j.1 < k)).card = e := by
            have hfeq : (insert r I').filter (fun j : Fin N => j.1 < k) =
                I'.filter (fun j : Fin N => j.1 < k) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hj, hjk⟩
                · exact absurd hjk hr
                · exact ⟨hj, hjk⟩
              · rintro ⟨hj, hjk⟩; exact ⟨Or.inr hj, hjk⟩
            rw [hfeq, hI'_filt]
          have hcard : (insert r I').card ≤ I'.card + 1 := Finset.card_insert_le _ _
          exact Submodule.smul_mem _ _ (ih (insert r I') t hfilt (by omega))
  exact hstep2 _ I t rfl hWt

end CharTwoHelper

/-! ### Part 2: Affine Subspaces in `𝔽₂^N`, Capped Promotion, and Exact Point-Promotion Theorem -/

/-- Standard `𝔽₂` inner product on `Fin N → ZMod 2`. -/
def vecDot {N : ℕ} (a x : Fin N → ZMod 2) : ZMod 2 :=
  ∑ i : Fin N, a i * x i

lemma vecDot_add_right {N : ℕ} (a x y : Fin N → ZMod 2) :
    vecDot a (x + y) = vecDot a x + vecDot a y := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vecDot_add_left {N : ℕ} (a b x : Fin N → ZMod 2) :
    vecDot (a + b) x = vecDot a x + vecDot b x := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma vecDot_smul_left {N : ℕ} (c : ZMod 2) (a x : Fin N → ZMod 2) :
    vecDot (c • a) x = c * vecDot a x := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma vecDot_comm {N : ℕ} (a x : Fin N → ZMod 2) : vecDot a x = vecDot x a := by
  unfold vecDot; congr 1; ext i; exact mul_comm _ _

/-- Non-empty affine subspace `H = (W, x₀) = {x | ∀ a ∈ W, ⟨a, x⟩ = ⟨a, x₀⟩}` of `𝔽₂^N`. -/
structure AffSub (N : ℕ) where
  W : Submodule (ZMod 2) (Fin N → ZMod 2)
  x₀ : Fin N → ZMod 2

/-- Codimension of an affine subspace `H = (W, x₀)`. -/
noncomputable def AffSub.codim {N : ℕ} (H : AffSub N) : ℕ :=
  Module.finrank (ZMod 2) H.W

/-- Finite set of points of `H` in `𝔽₂^N`. -/
noncomputable def AffSub.points {N : ℕ} (H : AffSub N) : Finset (Fin N → ZMod 2) := by
  classical
  exact Finset.univ.filter (fun x => ∀ a ∈ H.W, vecDot a x = vecDot a H.x₀)

lemma AffSub.mem_points {N : ℕ} {H : AffSub N} {x : Fin N → ZMod 2} :
    x ∈ H.points ↔ ∀ a ∈ H.W, vecDot a x = vecDot a H.x₀ := by
  classical
  simp [AffSub.points]

lemma AffSub.x₀_mem_points {N : ℕ} (H : AffSub N) : H.x₀ ∈ H.points :=
  AffSub.mem_points.mpr fun _ _ => rfl

/-- Cardinality of an affine subspace `H` of codimension `c` is `2 ^ (N - c)`. -/
lemma AffSub.card_points {N : ℕ} (H : AffSub N) :
    H.points.card = 2 ^ (N - H.codim) := by
  classical
  -- Map `x ↦ x + H.x₀` bijects `H.points` with `ker (x ↦ (a ∈ H.W ↦ vecDot a x))`.
  let L : (Fin N → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) H.W :=
    { toFun := fun v =>
        { toFun := fun a => vecDot a.1 v
          map_add' := fun a b => vecDot_add_left a.1 b.1 v
          map_smul' := fun c a => by simpa [smul_eq_mul] using vecDot_smul_left c a.1 v }
      map_add' := fun u v => LinearMap.ext fun a => vecDot_add_right a.1 u v
      map_smul' := fun c v => LinearMap.ext fun a => by
        change vecDot a.1 (c • v) = c * vecDot a.1 v
        rw [vecDot_comm, vecDot_smul_left, vecDot_comm] }
  have hLsurj : Function.Surjective L := by
    intro φ
    obtain ⟨ψ, hψ⟩ := φ.exists_extend
    refine ⟨fun i => ψ (Pi.single i 1), LinearMap.ext fun a => ?_⟩
    change vecDot a.1 (fun i => ψ (Pi.single i 1)) = φ a
    have ha : a.1 = ∑ i : Fin N, a.1 i • Pi.single i (1 : ZMod 2) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h1 := LinearMap.congr_fun hψ a
    change ψ a.1 = φ a at h1
    rw [← h1]
    conv_rhs => rw [ha]
    simp only [map_sum, map_smul, smul_eq_mul, vecDot]
  have hbij : H.points.card = Fintype.card (LinearMap.ker L) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x hx => ⟨x + H.x₀, LinearMap.mem_ker.mpr (LinearMap.ext fun a => by
        change vecDot a.1 (x + H.x₀) = 0
        rw [vecDot_add_right, AffSub.mem_points.mp hx a.1 a.2]
        exact CharTwo.add_self_eq_zero _)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        have hv : x₁ + H.x₀ = x₂ + H.x₀ := congrArg Subtype.val h
        exact add_right_cancel hv)
      (fun v _ => ⟨v.1 + H.x₀, AffSub.mem_points.mpr fun a ha => by
        have hv0 : vecDot a v.1 = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp v.2) ⟨a, ha⟩
        rw [vecDot_add_right, hv0, zero_add], Subtype.ext (by
          dsimp
          rw [add_assoc, vec_add_self, add_zero])⟩)
  rw [hbij]
  have hcardK := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
  rw [ZMod.card] at hcardK
  rw [hcardK]
  congr 1
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hrk
  change H.codim + Module.finrank (ZMod 2) (LinearMap.ker L) = N at hrk
  omega

lemma AffSub.codim_le {N : ℕ} (H : AffSub N) : H.codim ≤ N := by
  have hle : Module.finrank (ZMod 2) H.W ≤ Module.finrank (ZMod 2) (Fin N → ZMod 2) :=
    Submodule.finrank_le H.W
  simpa [AffSub.codim, Module.finrank_pi_fintype] using hle

/-- Indicator of an affine subspace `H` of codimension `≤ W`, multiplied by `λ^j` (`j < 2^k`),
lies in `reducedSpace W k α`. -/
lemma affIndicator_mul_pow_mem_reducedSpace {K : Type*} [Field K] [CharP K 2]
    {N W k : ℕ} (hk : k ≤ N) (α : Fin N → K) (hinj : Function.Injective (lamFn α))
    (H : AffSub N) (hcod : H.codim ≤ W) (j : ℕ) (hj : j < 2 ^ k) :
    (fun x => (if x ∈ H.points then (1 : K) else 0) * (lamFn α x) ^ j) ∈
      reducedSpace W k α := by
  classical
  -- Choose a basis `b : Fin H.codim → H.W` of `H.W`.
  let b := Module.finBasis (ZMod 2) H.W
  have hmem_iff : ∀ x : Fin N → ZMod 2, x ∈ H.points ↔
      ∀ p : Fin H.codim, vecDot (b p).1 x = vecDot (b p).1 H.x₀ := by
    intro x
    rw [AffSub.mem_points]
    constructor
    · intro hx p; exact hx (b p).1 (b p).2
    · intro hp a ha
      have hrep := (b.sum_repr ⟨a, ha⟩).symm
      have ha_eq : a = ∑ p : Fin H.codim, b.repr ⟨a, ha⟩ p • (b p).1 := by
        calc a = (⟨a, ha⟩ : H.W).1 := rfl
          _ = (∑ p : Fin H.codim, b.repr ⟨a, ha⟩ p • b p).1 := congrArg Subtype.val hrep
          _ = ∑ p : Fin H.codim, b.repr ⟨a, ha⟩ p • (b p).1 := by simp
      rw [ha_eq]
      have hdot : ∀ y, vecDot (∑ p : Fin H.codim, b.repr ⟨a, ha⟩ p • (b p).1) y =
          ∑ p : Fin H.codim, b.repr ⟨a, ha⟩ p * vecDot (b p).1 y := fun y => by
        clear hrep ha_eq
        induction (Finset.univ : Finset (Fin H.codim)) using Finset.induction_on with
        | empty => simp [vecDot]
        | insert p s hps ih =>
          rw [Finset.sum_insert hps, vecDot_add_left, vecDot_smul_left, ih, Finset.sum_insert hps]
      rw [hdot x, hdot H.x₀]
      congr 1; ext p; rw [hp p]
  -- Write the indicator `1_H(x)` as a product of `H.codim` degree-≤1 factors.
  have hind : ∀ x : Fin N → ZMod 2,
      (if x ∈ H.points then (1 : K) else 0) =
        ∏ p : Fin H.codim, (1 + z2K (vecDot (b p).1 H.x₀) +
          ∑ i : Fin N, z2K ((b p).1 i) * z2K (x i)) := by
    intro x
    have hfac : ∀ p : Fin H.codim,
        (1 + z2K (vecDot (b p).1 H.x₀) + ∑ i : Fin N, z2K ((b p).1 i) * z2K (x i) : K) =
        if vecDot (b p).1 x = vecDot (b p).1 H.x₀ then 1 else 0 := by
      intro p
      have hsum : (∑ i : Fin N, z2K ((b p).1 i) * z2K (x i) : K) = z2K (vecDot (b p).1 x) := by
        unfold vecDot
        rw [z2K_sum]
        congr 1; ext i; exact (z2K_mul _ _).symm
      rw [hsum]
      generalize vecDot (b p).1 x = u
      generalize vecDot (b p).1 H.x₀ = v
      rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
        simp [z2K, CharTwo.add_self_eq_zero]
    simp_rw [hfac]
    by_cases hx : x ∈ H.points
    · simp only [hx, ite_true]
      symm
      apply Finset.prod_eq_one
      intro p _
      simp [(hmem_iff x).mp hx p]
    · simp only [hx, ite_false]
      have hne : ∃ p : Fin H.codim, vecDot (b p).1 x ≠ vecDot (b p).1 H.x₀ := by
        by_contra hall; push Not at hall; exact hx ((hmem_iff x).mpr hall)
      obtain ⟨p, hp⟩ := hne
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])
  -- Show by induction on any `s : Finset (Fin H.codim)` that multiplying `monFn I * λ^j`
  -- by `∏ p ∈ s, (const_p + ∑ i, coeff_{p,i} * z2K (x i))` stays in `reducedSpace W k α`
  -- whenever `I.card + s.card ≤ W`!
  have hprod : ∀ s : Finset (Fin H.codim), ∀ I : Finset (Fin N),
      I.card + s.card ≤ W →
      (fun x => (∏ p ∈ s, ((1 : K) + z2K (vecDot (b p).1 H.x₀) +
        ∑ i : Fin N, z2K ((b p).1 i) * z2K (x i))) * monFn I x * (lamFn α x) ^ j) ∈
        reducedSpace W k α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro I hI
      have hdiv : j / 2 ^ k = 0 := Nat.div_eq_of_lt hj
      simpa [one_mul] using monFn_mul_pow_mem_reducedSpace hk α hinj I j (by omega)
    | insert p s hps ih =>
      intro I hI
      have hcard : I.card + s.card + 1 ≤ W := by
        rw [Finset.card_insert_of_notMem hps] at hI; omega
      have hsplit : (fun x => (∏ q ∈ insert p s, ((1 : K) + z2K (vecDot (b q).1 H.x₀) +
            ∑ i : Fin N, z2K ((b q).1 i) * z2K (x i))) * monFn I x * (lamFn α x) ^ j) =
          ((1 : K) + z2K (vecDot (b p).1 H.x₀)) •
            (fun x => (∏ q ∈ s, ((1 : K) + z2K (vecDot (b q).1 H.x₀) +
              ∑ i : Fin N, z2K ((b q).1 i) * z2K (x i))) * monFn I x * (lamFn α x) ^ j) +
          ∑ i : Fin N, (z2K ((b p).1 i) : K) •
            (fun x => (∏ q ∈ s, ((1 : K) + z2K (vecDot (b q).1 H.x₀) +
              ∑ r : Fin N, z2K ((b q).1 r) * z2K (x r))) *
              monFn (insert i I) x * (lamFn α x) ^ j) := by
        funext x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.prod_insert hps]
        rw [add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · ring
        · congr 1; ext i; rw [← monFn_insert]; ring
      rw [hsplit]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (ih I (by omega)))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih (insert i I) (by
          have := Finset.card_insert_le i I; omega)))
  have hfinal := hprod Finset.univ ∅ (by simpa using hcod)
  convert hfinal using 1
  funext x
  rw [hind x, monFn_empty, mul_one]

/-- Predicate: `U ⊆ 𝔽₂^N` is closed under Capped `(1 - 2^{-d})`-Promotion at codim cap `W`. -/
def IsPromClosed {N : ℕ} (W d : ℕ) (U : Finset (Fin N → ZMod 2)) : Prop :=
  ∀ H : AffSub N, H.codim ≤ W → 2 ^ d * (H.points \ U).card ≤ H.points.card → H.points ⊆ U

/-- The minimal Capped `(1 - 2^{-d})`-Promotion closure `U*` containing `U₀`. -/
noncomputable def promClosure {N : ℕ} (W d : ℕ) (U₀ : Finset (Fin N → ZMod 2)) :
    Finset (Fin N → ZMod 2) := by
  classical
  let F : Finset (Finset (Fin N → ZMod 2)) :=
    Finset.univ.filter (fun U => U₀ ⊆ U ∧ IsPromClosed W d U)
  exact F.inf id

lemma subset_promClosure {N : ℕ} (W d : ℕ) (U₀ : Finset (Fin N → ZMod 2)) :
    U₀ ⊆ promClosure W d U₀ := by
  classical
  unfold promClosure
  refine Finset.le_inf ?_
  intro U hU
  exact (Finset.mem_filter.mp hU).2.1

lemma promClosure_le_of_closed {N : ℕ} {W d : ℕ} {U₀ U : Finset (Fin N → ZMod 2)}
    (hsub : U₀ ⊆ U) (hcl : IsPromClosed W d U) :
    promClosure W d U₀ ⊆ U := by
  classical
  unfold promClosure
  exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hsub, hcl⟩)

lemma promClosure_isPromClosed {N : ℕ} (W d : ℕ) (U₀ : Finset (Fin N → ZMod 2)) :
    IsPromClosed W d (promClosure W d U₀) := by
  classical
  intro H hcod hdens
  unfold promClosure
  refine Finset.le_inf ?_
  intro U hU
  obtain ⟨hU0, hUcl⟩ := (Finset.mem_filter.mp hU).2
  have hle : promClosure W d U₀ ⊆ U := promClosure_le_of_closed hU0 hUcl
  have hsdiff : (H.points \ U).card ≤ (H.points \ promClosure W d U₀).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hle)
  exact hUcl H hcod (le_trans (Nat.mul_le_mul_left _ hsdiff) hdens)

lemma promClosure_mono {N : ℕ} {W d : ℕ} {A B : Finset (Fin N → ZMod 2)} (h : A ⊆ B) :
    promClosure W d A ⊆ promClosure W d B :=
  promClosure_le_of_closed (h.trans (subset_promClosure W d B)) (promClosure_isPromClosed W d B)

lemma promClosure_idem {N : ℕ} (W d : ℕ) (U₀ : Finset (Fin N → ZMod 2)) :
    promClosure W d (promClosure W d U₀) = promClosure W d U₀ :=
  Finset.Subset.antisymm
    (promClosure_le_of_closed (Finset.Subset.refl _) (promClosure_isPromClosed W d U₀))
    (subset_promClosure W d _)

/-- **Halving Reduction Lemma:** When `W + d ≤ N`, verifying `IsPromClosed W d U` only requires
checking affine subspaces of **exact** codimension `W`! -/
lemma isPromClosed_of_exact_codim {N W d : ℕ} (hNWd : W + d ≤ N)
    (U : Finset (Fin N → ZMod 2))
    (hexact : ∀ H : AffSub N, H.codim = W →
      2 ^ d * (H.points \ U).card ≤ H.points.card → H.points ⊆ U) :
    IsPromClosed W d U := by
  classical
  -- Induction on `gap = W - H.codim`.
  suffices h : ∀ gap : ℕ, ∀ H : AffSub N, H.codim ≤ W → W - H.codim = gap →
      2 ^ d * (H.points \ U).card ≤ H.points.card → H.points ⊆ U by
    intro H hcod hdens
    exact h (W - H.codim) H hcod rfl hdens
  intro gap
  induction gap with
  | zero =>
    intro H hcod hgap hdens
    exact hexact H (by omega) hdens
  | succ gap ih =>
    intro H hcod hgap hdens
    -- Strong induction on `m = (H.points \ U).card`: show `m = 0`!
    suffices hm : ∀ m : ℕ, ∀ H : AffSub N, H.codim ≤ W → W - H.codim = gap + 1 →
        (H.points \ U).card = m → 2 ^ d * m ≤ H.points.card → H.points ⊆ U by
      exact hm _ H hcod hgap rfl hdens
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro H hcod hgap hcard hdens
      by_cases hm0 : m = 0
      · rw [hm0, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        exact hcard
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        -- Pick `a ∉ H.W` separating two points of `H \ U` (or arbitrary `a ∉ H.W` if `m = 1`).
        have hcod_lt : H.codim < N := by omega
        -- First find an element `x₁ ∈ H.points \ U`.
        obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (hcard ▸ hm_pos)
        have hx₁H : x₁ ∈ H.points := (Finset.mem_sdiff.mp hx₁).1
        -- Helper: split `H` along any `a ∉ H.W` into two exact codim `H.codim + 1` halves!
        have hsplit_a : ∀ a : Fin N → ZMod 2, a ∉ H.W →
            ∃ (H₀ H₁ : AffSub N),
              H₀.codim = H.codim + 1 ∧ H₁.codim = H.codim + 1 ∧
              H₀.x₀ = x₁ ∧
              H₀.points ⊆ H.points ∧ H₁.points ⊆ H.points ∧
              Disjoint H₀.points H₁.points ∧ H₀.points ∪ H₁.points = H.points ∧
              (∀ x ∈ H₀.points, vecDot a x = vecDot a x₁) ∧
              (∀ x ∈ H₁.points, vecDot a x = vecDot a x₁ + 1) := by
          intro a ha
          -- Find `v` orthogonal to `H.W` with `vecDot a v = 1`.
          have hmk : H.W.mkQ a ≠ 0 := fun h0 => ha ((Submodule.Quotient.mk_eq_zero H.W).mp h0)
          let eSpan := LinearEquiv.toSpanNonzeroSingleton (ZMod 2)
            ((Fin N → ZMod 2) ⧸ H.W) (H.W.mkQ a) hmk
          obtain ⟨g, hg⟩ := eSpan.symm.toLinearMap.exists_extend
          let f : Module.Dual (ZMod 2) (Fin N → ZMod 2) := g.comp H.W.mkQ
          let v : Fin N → ZMod 2 := fun i => f (Pi.single i 1)
          have hv_dot : ∀ u, vecDot u v = f u := fun u => by
            have hu : u = ∑ i : Fin N, u i • Pi.single i (1 : ZMod 2) := by
              funext j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Ne.symm hij]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            conv_rhs => rw [hu]
            simp only [map_sum, map_smul, smul_eq_mul, vecDot, v]
          have hvW : ∀ w ∈ H.W, vecDot w v = 0 := fun w hw => by
            rw [hv_dot]; change g (Submodule.Quotient.mk w) = 0
            rw [(Submodule.Quotient.mk_eq_zero H.W).mpr hw, map_zero]
          have hva : vecDot a v = 1 := by
            rw [hv_dot]
            change g (H.W.mkQ a) = 1
            have hmem : H.W.mkQ a ∈ Submodule.span (ZMod 2) {H.W.mkQ a} :=
              Submodule.subset_span (Set.mem_singleton _)
            have h1 := LinearMap.congr_fun hg ⟨H.W.mkQ a, hmem⟩
            change g (H.W.mkQ a) = eSpan.symm ⟨H.W.mkQ a, hmem⟩ at h1
            rw [h1]
            have h2 : eSpan 1 = ⟨H.W.mkQ a, hmem⟩ :=
              Subtype.ext (by change (1 : ZMod 2) • H.W.mkQ a = H.W.mkQ a; exact one_smul _ _)
            rw [← h2]; exact eSpan.symm_apply_apply 1
          let W' := H.W ⊔ Submodule.span (ZMod 2) {a}
          have hcodW' : Module.finrank (ZMod 2) W' = H.codim + 1 := by
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.W (Submodule.span (ZMod 2) {a})
            have hinf : H.W ⊓ Submodule.span (ZMod 2) {a} = ⊥ := by
              rw [eq_bot_iff]
              intro u hu
              rcases Submodule.mem_span_singleton.mp hu.2 with ⟨c, rfl⟩
              rcases zmod2_cases c with rfl | rfl
              · simp
              · rw [one_smul] at hu ⊢; exact absurd hu.1 ha
            have hsp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a}) = 1 := by
              refine finrank_span_singleton (fun h0 => ha (h0 ▸ H.W.zero_mem))
            rw [hinf, finrank_bot, add_zero, hsp] at hmod
            exact hmod
          let H₀ : AffSub N := ⟨W', x₁⟩
          let H₁ : AffSub N := ⟨W', x₁ + v⟩
          have hmemW' : ∀ (y₀ x : Fin N → ZMod 2),
              (∀ u ∈ W', vecDot u x = vecDot u y₀) ↔
              (∀ w ∈ H.W, vecDot w x = vecDot w y₀) ∧ vecDot a x = vecDot a y₀ := by
            intro y₀ x
            constructor
            · intro h
              exact ⟨fun w hw => h w (Submodule.mem_sup_left hw),
                h a (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a)))⟩
            · rintro ⟨hW, ha'⟩ u hu
              rcases Submodule.mem_sup.mp hu with ⟨w, hw, z, hz, rfl⟩
              rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
              rw [vecDot_add_left, vecDot_add_left, hW w hw, vecDot_smul_left,
                vecDot_smul_left, ha']
          have hx₁_dot : ∀ w ∈ H.W, vecDot w x₁ = vecDot w H.x₀ := AffSub.mem_points.mp hx₁H
          have hx₁v_dot : ∀ w ∈ H.W, vecDot w (x₁ + v) = vecDot w H.x₀ := fun w hw => by
            rw [vecDot_add_right, hx₁_dot w hw, hvW w hw, add_zero]
          refine ⟨H₀, H₁, hcodW', hcodW', rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rw [AffSub.mem_points] at hx ⊢
            intro w hw; rw [(hmemW' x₁ x).mp hx |>.1 w hw, hx₁_dot w hw]
          · intro x hx
            rw [AffSub.mem_points] at hx ⊢
            intro w hw; rw [(hmemW' (x₁ + v) x).mp hx |>.1 w hw, hx₁v_dot w hw]
          · rw [Finset.disjoint_left]
            intro x h0 h1
            have ha0 := ((hmemW' x₁ x).mp (AffSub.mem_points.mp h0)).2
            have ha1 := ((hmemW' (x₁ + v) x).mp (AffSub.mem_points.mp h1)).2
            rw [vecDot_add_right, hva, ← ha0] at ha1
            have h10 : (1 : ZMod 2) = 0 := by
              have h' := congrArg (fun z => z + vecDot a x) ha1
              rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add] at h'
              exact h'.symm
            exact one_ne_zero h10
          · ext x
            simp only [Finset.mem_union, AffSub.mem_points]
            rw [hmemW' x₁ x, hmemW' (x₁ + v) x, vecDot_add_right, hva]
            constructor
            · rintro (⟨hW, _⟩ | ⟨hW, _⟩) w hw
              · rw [hW w hw, hx₁_dot w hw]
              · rw [hW w hw, hx₁v_dot w hw]
            · intro hW
              have hW0 : ∀ w ∈ H.W, vecDot w x = vecDot w x₁ := fun w hw =>
                (hW w hw).trans (hx₁_dot w hw).symm
              have hW1 : ∀ w ∈ H.W, vecDot w x = vecDot w (x₁ + v) := fun w hw =>
                (hW w hw).trans (hx₁v_dot w hw).symm
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              generalize vecDot a x = u
              generalize vecDot a x₁ = u₁
              rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases u₁ with rfl | rfl
              · exact Or.inl ⟨hW0, rfl⟩
              · exact Or.inr ⟨hW1, h11.symm⟩
              · exact Or.inr ⟨hW1, (zero_add 1).symm⟩
              · exact Or.inl ⟨hW0, rfl⟩
          · intro x hx; exact ((hmemW' x₁ x).mp (AffSub.mem_points.mp hx)).2
          · intro x hx
            have := ((hmemW' (x₁ + v) x).mp (AffSub.mem_points.mp hx)).2
            rwa [vecDot_add_right, hva] at this
        -- Case 1: `m = 1` (unique missing point `x₁`), pick ANY `a ∉ H.W`.
        by_cases hm1 : m = 1
        · have hex : ∃ a : Fin N → ZMod 2, a ∉ H.W := by
            by_contra hall; push Not at hall
            have htop : H.W = ⊤ := eq_top_iff.mpr fun a _ => hall a
            have hfin : H.codim = N := by
              unfold AffSub.codim; rw [htop, finrank_top]; simp
            omega
          obtain ⟨a, ha⟩ := hex
          obtain ⟨H₀, _, hcod0, _, hx0eq, hsub0, _, _, _, _, _⟩ := hsplit_a a ha
          have hcard0 : H₀.points.card = 2 ^ (N - (H.codim + 1)) := by
            rw [H₀.card_points, hcod0]
          have hmiss0 : (H₀.points \ U).card ≤ 1 := by
            calc (H₀.points \ U).card ≤ (H.points \ U).card :=
                  Finset.card_le_card (Finset.sdiff_subset_sdiff hsub0 (Finset.Subset.refl _))
              _ = 1 := hcard.trans hm1
          have hdens0 : 2 ^ d * (H₀.points \ U).card ≤ H₀.points.card := by
            rw [hcard0]
            calc 2 ^ d * (H₀.points \ U).card ≤ 2 ^ d * 1 := Nat.mul_le_mul_left _ hmiss0
              _ = 2 ^ d := mul_one _
              _ ≤ 2 ^ (N - (H.codim + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hH0U : H₀.points ⊆ U := ih H₀ (by omega) (by omega) hdens0
          have hx₁_in0 : x₁ ∈ H₀.points := hx0eq ▸ H₀.x₀_mem_points
          exact absurd (hH0U hx₁_in0) (Finset.mem_sdiff.mp hx₁).2
        -- Case 2: `m ≥ 2`, pick `x₂ ∈ H \ U` with `x₂ ≠ x₁`, and `a` separating `x₁, x₂`!
        · have hm2 : 2 ≤ m := by omega
          have hne2 : ((H.points \ U).erase x₁).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hx₁, hcard]; omega
          obtain ⟨x₂, hx₂⟩ := hne2
          have hx₂ne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂).1
          have hx₂s : x₂ ∈ H.points \ U := (Finset.mem_erase.mp hx₂).2
          have hx₂H : x₂ ∈ H.points := (Finset.mem_sdiff.mp hx₂s).1
          -- Find coordinate `j` where `x₁ j ≠ x₂ j`; let `a = Pi.single j 1`.
          obtain ⟨j, hj⟩ : ∃ j : Fin N, x₂ j ≠ x₁ j := by
            by_contra hall; push Not at hall; exact hx₂ne (funext hall)
          let a : Fin N → ZMod 2 := Pi.single j 1
          have hdot_a : ∀ x, vecDot a x = x j := fun x => by
            unfold vecDot a
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact absurd (Finset.mem_univ j) h
          have ha_notW : a ∉ H.W := by
            intro haW
            have h1 := AffSub.mem_points.mp hx₁H a haW
            have h2 := AffSub.mem_points.mp hx₂H a haW
            rw [hdot_a] at h1 h2
            exact hj (h2.trans h1.symm)
          obtain ⟨H₀, H₁, hcod0, hcod1, _, hsub0, hsub1, hdisj, hunion, ha0, ha1⟩ :=
            hsplit_a a ha_notW
          -- `x₁ ∈ H₀ \ U` and `x₂ ∈ H₁ \ U`, so BOTH halves have `≥ 1` missing point!
          have hx₁_0 : x₁ ∈ H₀.points \ U := by
            refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hx₁).2⟩
            have hmem : x₁ ∈ H₀.points ∪ H₁.points := hunion.symm ▸ hx₁H
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · have h1 := ha1 x₁ h
              have h10 : (1 : ZMod 2) = 0 := by
                have h' := congrArg (fun z => z + vecDot a x₁) h1
                rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add] at h'
                exact h'.symm
              exact absurd h10 one_ne_zero
          have hx₂_1 : x₂ ∈ H₁.points \ U := by
            refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hx₂s).2⟩
            have hmem : x₂ ∈ H₀.points ∪ H₁.points := hunion.symm ▸ hx₂H
            rcases Finset.mem_union.mp hmem with h | h
            · have := ha0 x₂ h; rw [hdot_a, hdot_a] at this; exact absurd this hj
            · exact h
          -- Sum of missing counts equals `m`.
          have hdisj_sdiff : Disjoint (H₀.points \ U) (H₁.points \ U) :=
            Finset.disjoint_left.mpr fun x h0 h1 =>
              Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h0).1 (Finset.mem_sdiff.mp h1).1
          have hsum_miss : (H₀.points \ U).card + (H₁.points \ U).card = m := by
            rw [← Finset.card_union_of_disjoint hdisj_sdiff,
              ← Finset.union_sdiff_distrib, hunion, hcard]
          have hcardH : H.points.card = 2 * H₀.points.card := by
            rw [H.card_points, H₀.card_points, hcod0]
            have hsub : N - H.codim = (N - (H.codim + 1)) + 1 := by omega
            rw [hsub, pow_succ, mul_comm]
          have hcardH1 : H₁.points.card = H₀.points.card := by
            rw [H₀.card_points, H₁.card_points, hcod0, hcod1]
          -- Whichever half has smaller missing count satisfies `2^d * miss ≤ |half|`, hence `⊆ U`,
          -- contradicting `x₁ ∈ H₀ \ U` or `x₂ ∈ H₁ \ U`!
          by_cases hle : (H₀.points \ U).card ≤ (H₁.points \ U).card
          · have hdens0 : 2 ^ d * (H₀.points \ U).card ≤ H₀.points.card := by
              have h2 : 2 * (H₀.points \ U).card ≤ m := by omega
              have hmul : 2 * (2 ^ d * (H₀.points \ U).card) ≤ 2 * H₀.points.card := by
                calc 2 * (2 ^ d * (H₀.points \ U).card)
                    = 2 ^ d * (2 * (H₀.points \ U).card) := by ring
                  _ ≤ 2 ^ d * m := Nat.mul_le_mul_left _ h2
                  _ ≤ H.points.card := hdens
                  _ = 2 * H₀.points.card := hcardH
              omega
            have hH0U : H₀.points ⊆ U := ih H₀ (by omega) (by omega) hdens0
            exact absurd (hH0U (Finset.mem_sdiff.mp hx₁_0).1) (Finset.mem_sdiff.mp hx₁_0).2
          · have hdens1 : 2 ^ d * (H₁.points \ U).card ≤ H₁.points.card := by
              have h2 : 2 * (H₁.points \ U).card ≤ m := by omega
              have hmul : 2 * (2 ^ d * (H₁.points \ U).card) ≤ 2 * H₁.points.card := by
                calc 2 * (2 ^ d * (H₁.points \ U).card)
                    = 2 ^ d * (2 * (H₁.points \ U).card) := by ring
                  _ ≤ 2 ^ d * m := Nat.mul_le_mul_left _ h2
                  _ ≤ H.points.card := hdens
                  _ = 2 * H₀.points.card := hcardH
                  _ = 2 * H₁.points.card := by rw [hcardH1]
              omega
            have hH1U : H₁.points ⊆ U := ih H₁ (by omega) (by omega) hdens1
            exact absurd (hH1U (Finset.mem_sdiff.mp hx₂_1).1) (Finset.mem_sdiff.mp hx₂_1).2

/-- **Vandermonde Promotion Invariance:**
If `f : (Fin N → ZMod 2) → K` is orthogonal to `reducedSpace W k α`, then `{x | f x = 0}` is
closed under Capped `(1 - 2^{-d})`-Promotion at codim cap `W` (where `k = N - (W + d)`). -/
lemma zeroSet_isPromClosed {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
    {N W d : ℕ} (hNWd : W + d ≤ N) (α : Fin N → K) (hinj : Function.Injective (lamFn α))
    (f : (Fin N → ZMod 2) → K)
    (horth : ∀ g ∈ reducedSpace W (N - (W + d)) α, ∑ x : Fin N → ZMod 2, f x * g x = 0) :
    IsPromClosed W d (Finset.univ.filter (fun x => f x = 0)) := by
  classical
  set k := N - (W + d)
  have hk : k ≤ N := Nat.sub_le _ _
  refine isPromClosed_of_exact_codim hNWd _ fun H hcod hdens => ?_
  set U := Finset.univ.filter (fun x => f x = 0)
  set T := H.points \ U
  -- Compute `T.card ≤ 2^k`.
  have hTcard : T.card ≤ 2 ^ k := by
    have hHcard : H.points.card = 2 ^ d * 2 ^ k := by
      rw [H.card_points, hcod, ← pow_add]
      congr 1; omega
    rw [hHcard] at hdens
    exact Nat.le_of_mul_le_mul_left hdens (Nat.two_pow_pos d)
  -- For every `j < 2^k`, `∑ x ∈ T, f x * (lamFn α x)^j = 0`.
  have hsumT : ∀ j : ℕ, j < 2 ^ k → ∑ x ∈ T, f x * (lamFn α x) ^ j = 0 := by
    intro j hj
    have hmem := affIndicator_mul_pow_mem_reducedSpace hk α hinj H (le_of_eq hcod) j hj
    have h0 := horth _ hmem
    have hsplit : ∑ x : Fin N → ZMod 2,
          f x * ((if x ∈ H.points then (1 : K) else 0) * (lamFn α x) ^ j) =
        ∑ x ∈ T, f x * (lamFn α x) ^ j := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [(Finset.mem_sdiff.mp hx).1]
      · intro x _ hxT
        by_cases hxH : x ∈ H.points
        · have hxU : x ∈ U := by
            by_contra hnot; exact hxT (Finset.mem_sdiff.mpr ⟨hxH, hnot⟩)
          have hfx : f x = 0 := (Finset.mem_filter.mp hxU).2
          simp [hfx]
        · simp [hxH]
    rw [← hsplit]; exact h0
  -- Apply Vandermonde determinant to `T`!
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let v : Fin T.card → K := fun i => lamFn α (e i).1
  let w : Fin T.card → K := fun i => f (e i).1
  have hVM : (Matrix.vandermonde v).vecMul w = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, v, w]
    have hbij : ∑ i : Fin T.card, f (e i).1 * (lamFn α (e i).1) ^ j.1 =
        ∑ x ∈ T, f x * (lamFn α x) ^ j.1 := by
      rw [← Finset.sum_coe_sort T (fun x => f x * (lamFn α x) ^ j.1)]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hbij]
    exact hsumT j.1 (lt_of_lt_of_le j.2 hTcard)
  have hdet : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr fun h =>
      hij (e.injective (Subtype.ext (hinj h.symm)))
  have hw0 : w = 0 := by
    have hdetT : (Matrix.vandermonde v).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]; exact hdet
    have hmul : (Matrix.vandermonde v).transpose.mulVec w = 0 := by
      simpa [Matrix.mulVec_transpose] using hVM
    exact Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  -- Therefore `T = ∅`, i.e., `H.points ⊆ U`!
  intro x hxH
  by_contra hxU
  have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨hxH, hxU⟩
  let i := e.symm ⟨x, hxT⟩
  have hfx : f x = 0 := by
    have hi := congrFun hw0 i
    simpa [w, i] using hi
  exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)

/-- **Binomial Complement Identity:**
`2^M = ∑ s ≤ W, choose M s + ∑ t < d, choose M t` when `M = W + d`. -/
lemma two_pow_eq_sum_choose_add (W d : ℕ) :
    2 ^ (W + d) =
      (∑ s ∈ Finset.range (W + 1), Nat.choose (W + d) s) +
      (∑ t ∈ Finset.range d, Nat.choose (W + d) t) := by
  have htot := Nat.sum_range_choose (W + d)
  rw [← htot]
  have hsplit : Finset.range (W + d + 1) =
      Finset.range (W + 1) ∪ (Finset.range d).image (fun t => W + d - t) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hm
      by_cases hmw : m < W + 1
      · exact Or.inl hmw
      · exact Or.inr ⟨W + d - m, by omega, by omega⟩
    · rintro (hmw | ⟨t, ht, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (W + 1)) ((Finset.range d).image (fun t => W + d - t)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rcases Finset.mem_image.mp hm2 with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    exact Nat.choose_symm (by omega)
  · intro t₁ ht₁ t₂ ht₂ h
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    dsimp at h
    omega

/-- **Exact Point-Promotion Theorem (Pillar 1 + Pillar 2 Combined):**
For any `N ≥ W + d` (`N ≥ 1`) and any `B ⊆ 𝔽₂^N` whose Capped `(1 - 2^{-d})`-Promotion closure
(at codim cap `W`) equals all of `𝔽₂^N`:
  `2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W + d) t) ≤ B.card`. -/
theorem point_promotion_lower_bound {N W d : ℕ} (hN : 0 < N) (hNWd : W + d ≤ N)
    (B : Finset (Fin N → ZMod 2))
    (hfull : promClosure W d B = Finset.univ) :
    2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W + d) t) ≤ B.card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 N
  let _ : Fintype K := Fintype.ofFinite K
  -- Extract a `ZMod 2`-basis `α : Fin N → K` so `lamFn α` is injective!
  have hcardK : Fintype.card K = 2 ^ N := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 N (Nat.ne_of_gt hN)
  have hfinK : Module.finrank (ZMod 2) K = N := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card, hcardK] at h1
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1).symm
  let bK : Module.Basis (Fin N) (ZMod 2) K := Module.finBasisOfFinrankEq (ZMod 2) K hfinK
  let α : Fin N → K := fun i => bK i
  have hlam_inj : Function.Injective (lamFn α) := by
    -- Notice `z2K (x i) * α i = (x i) • bK i` in `GaloisField 2 N`!
    have hsmul : ∀ (c : ZMod 2) (u : K), z2K c * u = c • u := fun c u => by
      rcases zmod2_cases c with rfl | rfl <;> simp [z2K]
    intro x₁ x₂ h
    have heq : ∑ i : Fin N, x₁ i • bK i = ∑ i : Fin N, x₂ i • bK i := by
      simpa [lamFn, α, hsmul] using h
    have hrepr := congrArg bK.repr heq
    funext i
    have hi := congrFun (congrArg DFunLike.coe hrepr) i
    simpa [map_sum, map_smul, bK.repr_self, Finsupp.single_apply] using hi
  -- Define `orthMap : (𝔽₂^N → K) →ₗ[K] Dual K (reducedSpace W k α)` and `V = ker orthMap`.
  set k := N - (W + d)
  have hk : k ≤ N := Nat.sub_le _ _
  let S := reducedSpace W k α
  let orthMap : ((Fin N → ZMod 2) → K) →ₗ[K] Module.Dual K S :=
    { toFun := fun f =>
        { toFun := fun g => ∑ x : Fin N → ZMod 2, f x * g.1 x
          map_add' := fun g₁ g₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c g => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; congr 1; ext x; ring }
      map_add' := fun f₁ f₂ => LinearMap.ext fun g => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          LinearMap.add_apply]
      map_smul' := fun c f => LinearMap.ext fun g => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        rw [Finset.mul_sum]; congr 1; ext x; ring }
  let V := LinearMap.ker orthMap
  -- Lower bound `finrank K V`!
  have hfinV : 2 ^ k * (∑ t ∈ Finset.range d, Nat.choose (W + d) t) ≤ Module.finrank K V := by
    have hrk := LinearMap.finrank_range_add_finrank_ker orthMap
    have hdom : Module.finrank K ((Fin N → ZMod 2) → K) = 2 ^ N := by
      simp [Fintype.card_pi, ZMod.card]
    have hrg : Module.finrank K (LinearMap.range orthMap) ≤ Module.finrank K S := by
      calc Module.finrank K (LinearMap.range orthMap)
          ≤ Module.finrank K (Module.Dual K S) := Submodule.finrank_le _
        _ = Module.finrank K S := Subspace.dual_finrank_eq
    have hS : Module.finrank K S ≤ 2 ^ k * ∑ s ∈ Finset.range (W + 1), Nat.choose (W + d) s := by
      have h := finrank_reducedSpace_le W k hk α
      have hNk : N - k = W + d := by omega
      rwa [hNk] at h
    have h2N : 2 ^ N = 2 ^ k * (∑ s ∈ Finset.range (W + 1), Nat.choose (W + d) s) +
        2 ^ k * (∑ t ∈ Finset.range d, Nat.choose (W + d) t) := by
      rw [← mul_add, ← two_pow_eq_sum_choose_add W d, ← pow_add]
      congr 1; omega
    change Module.finrank K (LinearMap.range orthMap) + Module.finrank K V = _ at hrk
    omega
  -- Evaluation map `ev_B : V →ₗ[K] (B → K)` is INJECTIVE because `promClosure W d B = univ`!
  let evB : V →ₗ[K] (B → K) :=
    { toFun := fun f x => f.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective evB := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hhorth : ∀ g ∈ S, ∑ x : Fin N → ZMod 2, f.1 x * g x = 0 := fun g hg =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp f.2) ⟨g, hg⟩
    have hcl := zeroSet_isPromClosed hNWd α hlam_inj f.1 hhorth
    have hBsub : B ⊆ Finset.univ.filter (fun x => f.1 x = 0) := by
      intro x hxB
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, congrFun hf ⟨x, hxB⟩⟩
    have hcl_sub : promClosure W d B ⊆ Finset.univ.filter (fun x => f.1 x = 0) :=
      promClosure_le_of_closed hBsub hcl
    rw [hfull] at hcl_sub
    ext x
    exact (Finset.mem_filter.mp (hcl_sub (Finset.mem_univ x))).2
  have hle_B : Module.finrank K V ≤ B.card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hev_inj
    simpa [Module.finrank_pi_fintype, Fintype.card_coe] using h1
  exact le_trans hfinV hle_B

/-! ### Part 3: Lifted-Hamming-Ball Subspace-Seed Lemma & Arbitrary-`N` Subspace Bound -/

/-- **Lifted-Hamming-Ball Subspace-Seed Lemma (Pillar 3):**
For any affine subspace `E` of `𝔽₂^N` with `E.codim = r ≤ W` and `W + d ≤ N`, there exists a
seed `B_E ⊆ E.points` of size `2^(N - (W + d)) * ∑ t < d, choose (W - r + d) t` such that
`E.points ⊆ promClosure W d B_E`. -/
lemma exists_subspace_lifted_seed {N W d r : ℕ} (hNWd : W + d ≤ N) (hrW : r ≤ W)
    (E : AffSub N) (hcodE : E.codim = r) :
    ∃ B : Finset (Fin N → ZMod 2),
      B.card = 2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t) ∧
      E.points ⊆ promClosure W d B := by
  classical
  set k := N - (W + d)
  set Δ := W - r
  -- Let `L_E = {v | ∀ a ∈ E.W, vecDot a v = 0}` be the direction subspace of `E`, of dim `N - r`.
  let L_E : Submodule (ZMod 2) (Fin N → ZMod 2) :=
    { carrier := {v | ∀ a ∈ E.W, vecDot a v = 0}
      zero_mem' := fun a _ => by simp [vecDot]
      add_mem' := fun {u v} hu hv a ha => by rw [vecDot_add_right, hu a ha, hv a ha, add_zero]
      smul_mem' := fun c {v} hv a ha => by
        rw [vecDot_comm, vecDot_smul_left, vecDot_comm, hv a ha, mul_zero] }
  have hcard_LE : Fintype.card L_E = 2 ^ (N - r) := by
    have hbij : E.points.card = Fintype.card L_E := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun x hx => ⟨x + E.x₀, fun a ha => by
          rw [vecDot_add_right, AffSub.mem_points.mp hx a ha]
          exact CharTwo.add_self_eq_zero _⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => add_right_cancel (congrArg Subtype.val h))
        (fun v _ => ⟨v.1 + E.x₀, AffSub.mem_points.mpr fun a ha => by
          rw [vecDot_add_right, v.2 a ha, zero_add],
          Subtype.ext (by dsimp; rw [add_assoc, vec_add_self, add_zero])⟩)
    rw [← hbij, E.card_points, hcodE]
  have hfin_LE : Module.finrank (ZMod 2) L_E = (Δ + d) + k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := L_E)
    rw [ZMod.card, hcard_LE] at h1
    have h2 := (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1).symm
    omega
  -- Choose a `ZMod 2`-basis of `L_E` indexed by `Fin ((Δ + d) + k)` and split into `(y, z)`.
  let bE : Module.Basis (Fin ((Δ + d) + k)) (ZMod 2) L_E :=
    Module.finBasisOfFinrankEq (ZMod 2) L_E hfin_LE
  -- Affine isomorphism `φ : (Fin (Δ + d) → ZMod 2) × (Fin k → ZMod 2) ↪ Fin N → ZMod 2` onto `E`.
  let combine : (Fin (Δ + d) → ZMod 2) × (Fin k → ZMod 2) → Fin ((Δ + d) + k) → ZMod 2 :=
    fun yz j => if h : j.1 < Δ + d then yz.1 ⟨j.1, h⟩ else yz.2 ⟨j.1 - (Δ + d), by omega⟩
  let φ : (Fin (Δ + d) → ZMod 2) × (Fin k → ZMod 2) → (Fin N → ZMod 2) :=
    fun yz => E.x₀ + (bE.equivFun.symm (combine yz)).1
  have hcomb_inj : Function.Injective combine := by
    intro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
    ext i
    · have hi := congrFun h ⟨i.1, by omega⟩
      simpa [combine, i.2] using hi
    · have hi := congrFun h ⟨(Δ + d) + i.1, by omega⟩
      have hnot : ¬ (Δ + d) + i.1 < Δ + d := by omega
      simpa [combine, hnot] using hi
  have hφ_inj : Function.Injective φ := fun a b h =>
    hcomb_inj (bE.equivFun.symm.injective (Subtype.ext (add_left_cancel h)))
  have hφ_mem : ∀ yz, φ yz ∈ E.points := fun yz => by
    rw [AffSub.mem_points]
    intro a ha
    rw [vecDot_add_right, (bE.equivFun.symm (combine yz)).2 a ha, add_zero]
  have hφ_surj : ∀ x ∈ E.points, ∃ yz, φ yz = x := by
    intro x hx
    let v : L_E := ⟨x + E.x₀, fun a ha => by
      rw [vecDot_add_right, AffSub.mem_points.mp hx a ha]
      exact CharTwo.add_self_eq_zero _⟩
    let coords := bE.equivFun v
    let y : Fin (Δ + d) → ZMod 2 := fun i => coords ⟨i.1, by omega⟩
    let z : Fin k → ZMod 2 := fun j => coords ⟨(Δ + d) + j.1, by omega⟩
    refine ⟨(y, z), ?_⟩
    have hce : combine (y, z) = coords := by
      funext j
      by_cases hj : j.1 < Δ + d
      · simp [combine, hj, y]
      · simp only [combine, hj, dite_false, z]
        congr 1; apply Fin.ext; dsimp; omega
    change E.x₀ + (bE.equivFun.symm (combine (y, z))).1 = x
    rw [hce, bE.equivFun.symm_apply_apply]
    change E.x₀ + (x + E.x₀) = x
    rw [add_comm x E.x₀, ← add_assoc, vec_add_self, zero_add]
  -- Hamming weight of `y : Fin (Δ + d) → ZMod 2`.
  let wt : (Fin (Δ + d) → ZMod 2) → ℕ := fun y => (Finset.univ.filter (fun i => y i ≠ 0)).card
  let B_dom : Finset ((Fin (Δ + d) → ZMod 2) × (Fin k → ZMod 2)) :=
    (Finset.univ.filter (fun y => wt y < d)) ×ˢ Finset.univ
  let B : Finset (Fin N → ZMod 2) := B_dom.image φ
  -- Cardinality of `B`.
  have hBcard : B.card = 2 ^ k * ∑ t ∈ Finset.range d, Nat.choose (Δ + d) t := by
    rw [Finset.card_image_of_injective _ hφ_inj]
    simp only [B_dom, Finset.card_product, Finset.card_univ, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Fintype.card_fin]
    rw [mul_comm]
    congr 1
    -- Biject `{y : Fin (Δ+d) → ZMod 2 | wt y < d}` with `Finset.powerset` of card `< d`!
    let S_sub : Finset (Finset (Fin (Δ + d))) :=
      (Finset.range d).biUnion (fun t => (Finset.univ : Finset (Fin (Δ + d))).powersetCard t)
    have hbij : (Finset.univ.filter (fun y : Fin (Δ + d) → ZMod 2 => wt y < d)).card =
        S_sub.card := by
      refine Finset.card_bij (fun y _ => Finset.univ.filter (fun i => y i ≠ 0))
        (fun y hy => by
          simp only [S_sub, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          exact ⟨wt y, (Finset.mem_filter.mp hy).2, rfl⟩)
        (fun y₁ _ y₂ _ h => by
          funext i
          have hi : y₁ i ≠ 0 ↔ y₂ i ≠ 0 := by
            have := Finset.ext_iff.mp h i
            simpa using this
          rcases zmod2_cases (y₁ i) with h1 | h1 <;> rcases zmod2_cases (y₂ i) with h2 | h2 <;>
            simp_all)
        (fun I hI => by
          let y : Fin (Δ + d) → ZMod 2 := fun i => if i ∈ I then 1 else 0
          have hyI : Finset.univ.filter (fun i => y i ≠ 0) = I := by
            ext i; simp [y]
          simp only [S_sub, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hI
          rcases hI with ⟨t, ht, hcardI⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [wt, hyI, hcardI, ht]⟩, hyI⟩)
    rw [hbij, Finset.card_biUnion]
    · simp [Finset.card_powersetCard]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Show `∀ w, ∀ y z, wt y = w → φ (y, z) ∈ promClosure W d B` by strong induction on `w`!
  have hind : ∀ w : ℕ, ∀ y : Fin (Δ + d) → ZMod 2, wt y = w →
      ∀ z : Fin k → ZMod 2, φ (y, z) ∈ promClosure W d B := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro y hwy z
      by_cases hwd : w < d
      · exact subset_promClosure W d B (Finset.mem_image.mpr
          ⟨(y, z), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy ▸ hwd⟩, Finset.mem_univ _⟩, rfl⟩)
      · -- `w ≥ d`: pick a subset `I ⊆ supp(y)` of cardinality `d`.
        have hdw : d ≤ (Finset.univ.filter (fun i => y i ≠ 0)).card := by
          change d ≤ wt y; omega
        obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdw
        -- Build the `(d + k)`-dim affine subspace `H` fixing all coordinates outside `I` and `z`!
        -- Let `W_H` be the annihilator of the linear subspace `L_H = span{bE i | i ∈ I ∨ i ≥ Δ+d}`.
        let keepIdx : Finset (Fin ((Δ + d) + k)) :=
          Finset.univ.filter (fun j : Fin ((Δ + d) + k) =>
            (∃ h : j.1 < Δ + d, ⟨j.1, h⟩ ∈ I) ∨ Δ + d ≤ j.1)
        let L_H : Submodule (ZMod 2) (Fin N → ZMod 2) :=
          Submodule.span (ZMod 2) (keepIdx.image (fun j => (bE j).1) : Set _)
        let W_H : Submodule (ZMod 2) (Fin N → ZMod 2) :=
          { carrier := {a | ∀ v ∈ L_H, vecDot a v = 0}
            zero_mem' := fun v _ => by simp [vecDot]
            add_mem' := fun {a₁ a₂} h1 h2 v hv => by
              rw [vecDot_add_left, h1 v hv, h2 v hv, add_zero]
            smul_mem' := fun c {a} ha v hv => by rw [vecDot_smul_left, ha v hv, mul_zero] }
        let H : AffSub N := ⟨W_H, φ (y, z)⟩
        -- Exact characterization of `H.points`: `{φ (y', z') | ∀ i ∉ I, y' i = y i}`!
        let H_dom : Finset ((Fin (Δ + d) → ZMod 2) × (Fin k → ZMod 2)) :=
          (Finset.univ.filter (fun y' : Fin (Δ + d) → ZMod 2 => ∀ i ∉ I, y' i = y i)) ×ˢ
            Finset.univ
        have hHdom_card : H_dom.card = 2 ^ (d + k) := by
          simp only [H_dom, Finset.card_product, Finset.card_univ, Fintype.card_pi, ZMod.card,
            Finset.prod_const, Fintype.card_fin]
          rw [pow_add]
          congr 1
          -- Biject `{y' | ∀ i ∉ I, y' i = y i}` with `I → ZMod 2` (size `2^d`)!
          have hbij : (Finset.univ.filter
              (fun y' : Fin (Δ + d) → ZMod 2 => ∀ i ∉ I, y' i = y i)).card =
              Fintype.card (I → ZMod 2) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun y' _ i => y' i.1)
              (fun _ _ => Finset.mem_univ _)
              (fun y₁ hy₁ y₂ hy₂ h => by
                funext i
                by_cases hi : i ∈ I
                · exact congrFun h ⟨i, hi⟩
                · rw [(Finset.mem_filter.mp hy₁).2 i hi, (Finset.mem_filter.mp hy₂).2 i hi])
              (fun f _ => ⟨fun i => if h : i ∈ I then f ⟨i, h⟩ else y i,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩,
                by funext ⟨i, hi⟩; simp [hi]⟩)
          rw [hbij, Fintype.card_pi]
          simp [ZMod.card, hIcard]
        -- Show `H_dom.image φ ⊆ H.points`.
        have hHimg_sub : H_dom.image φ ⊆ H.points := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨y', z'⟩, hdom, rfl⟩
          have hy'_eq : ∀ i ∉ I, y' i = y i :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hdom).1).2
          rw [AffSub.mem_points]
          intro a ha
          -- Show `φ (y', z') + φ (y, z) ∈ L_H`.
          have hdiff : φ (y', z') + φ (y, z) ∈ L_H := by
            have h1 : φ (y', z') + φ (y, z) =
                (bE.equivFun.symm (combine (y', z') + combine (y, z))).1 := by
              simp only [φ, map_add, Submodule.coe_add]
              rw [add_comm E.x₀, add_assoc, ← add_assoc E.x₀ E.x₀, vec_add_self, zero_add]
            rw [h1]
            -- Expand `bE.equivFun.symm v = ∑ j, v j • bE j`.
            have hexp : (bE.equivFun.symm (combine (y', z') + combine (y, z))).1 =
                ∑ j : Fin ((Δ + d) + k),
                  (combine (y', z') j + combine (y, z) j) • (bE j).1 := by
              rw [bE.equivFun_symm_apply]
              simp
            rw [hexp]
            refine Submodule.sum_mem L_H fun j _ => ?_
            by_cases hjk : j ∈ keepIdx
            · exact Submodule.smul_mem _ _ (Submodule.subset_span
                (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hjk)))
            · -- Outside `keepIdx`, `j < Δ + d` and `j ∉ I`, so `y' j = y j`, coeff is `0`!
              have hjlt : j.1 < Δ + d := by
                by_contra hge; push Not at hge
                exact hjk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hge⟩)
              have hjnotI : ⟨j.1, hjlt⟩ ∉ I := fun hI =>
                hjk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hjlt, hI⟩⟩)
              have hcoeff : combine (y', z') j + combine (y, z) j = 0 := by
                simp only [combine, hjlt, dite_true, hy'_eq ⟨j.1, hjlt⟩ hjnotI]
                exact CharTwo.add_self_eq_zero _
              rw [hcoeff, zero_smul]; exact Submodule.zero_mem _
          have h0 : vecDot a (φ (y', z') + φ (y, z)) = 0 := ha _ hdiff
          rw [vecDot_add_right] at h0
          exact CharTwo.add_eq_zero.mp h0
        -- Compute `H.codim ≤ W` (in fact `H.points.card = 2^(d+k)`, hence `H.codim = W`!).
        have hkeep_card : keepIdx.card = d + k := by
          have hpart : keepIdx =
              (I.image (fun i : Fin (Δ + d) => (⟨i.1, by omega⟩ : Fin ((Δ + d) + k)))) ∪
              (Finset.univ.image
                (fun j : Fin k => (⟨(Δ + d) + j.1, by omega⟩ : Fin ((Δ + d) + k)))) := by
            ext j
            simp only [keepIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image]
            constructor
            · rintro (⟨h, hI⟩ | hge)
              · exact Or.inl ⟨⟨j.1, h⟩, hI, rfl⟩
              · exact Or.inr ⟨⟨j.1 - (Δ + d), by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro (⟨i, hI, hj_eq⟩ | ⟨i, hj_eq⟩)
              · subst hj_eq; exact Or.inl ⟨i.2, hI⟩
              · subst hj_eq; exact Or.inr (by dsimp; omega)
          rw [hpart, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
            Finset.card_image_of_injective]
          · simp [hIcard]
          · intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · rw [Finset.disjoint_left]
            intro j h1 h2
            rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨l, _, h⟩
            have hv := congrArg Fin.val h; dsimp at hv; omega
        have hLH_fin : Module.finrank (ZMod 2) L_H ≤ d + k := by
          let Lset : Set (Fin N → ZMod 2) := ↑(keepIdx.image (fun j => (bE j).1))
          have h1 : Module.finrank (ZMod 2) L_H ≤ (keepIdx.image (fun j => (bE j).1)).card := by
            calc Module.finrank (ZMod 2) L_H
                ≤ Lset.toFinset.card := finrank_span_le_card Lset
              _ = (keepIdx.image (fun j => (bE j).1)).card := by simp [Lset]
          calc Module.finrank (ZMod 2) L_H
              ≤ (keepIdx.image (fun j => (bE j).1)).card := h1
            _ ≤ keepIdx.card := Finset.card_image_le
            _ = d + k := hkeep_card
        -- Also `H.points.card ≥ (H_dom.image φ).card = 2^(d+k)`.
        have hHcard_ge : 2 ^ (d + k) ≤ H.points.card := by
          rw [← hHdom_card, ← Finset.card_image_of_injective H_dom hφ_inj]
          exact Finset.card_le_card hHimg_sub
        -- Upper bound `H.points.card = 2^(N - H.codim)` and `H.codim = N - dim L_H ≥ W`?
        -- Even cleaner: `finrank W_H + finrank L_H = N`!
        have hWH_fin : H.codim + Module.finrank (ZMod 2) L_H = N := by
          -- `W_H = ker (a ↦ (v ∈ L_H ↦ vecDot a v))`, which is surjective onto `Dual L_H`!
          let ψ : (Fin N → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) L_H :=
            { toFun := fun a =>
                { toFun := fun v => vecDot a v.1
                  map_add' := fun u v => vecDot_add_right a u.1 v.1
                  map_smul' := fun c v => by
                    change vecDot a (c • v.1) = c * vecDot a v.1
                    rw [vecDot_comm, vecDot_smul_left, vecDot_comm] }
              map_add' := fun a₁ a₂ => LinearMap.ext fun v => vecDot_add_left a₁ a₂ v.1
              map_smul' := fun c a => LinearMap.ext fun v => by
                simpa [smul_eq_mul] using vecDot_smul_left c a v.1 }
          have hsurj : Function.Surjective ψ := by
            intro θ
            obtain ⟨η, hη⟩ := θ.exists_extend
            refine ⟨fun i => η (Pi.single i 1), LinearMap.ext fun v => ?_⟩
            change vecDot (fun i => η (Pi.single i 1)) v.1 = θ v
            have hv : v.1 = ∑ i : Fin N, v.1 i • Pi.single i (1 : ZMod 2) := by
              funext j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Ne.symm hij]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            have h1 := LinearMap.congr_fun hη v
            change η v.1 = θ v at h1
            rw [← h1]
            conv_rhs => rw [hv]
            simp only [map_sum, map_smul, smul_eq_mul, vecDot]
            congr 1; ext i; exact mul_comm _ _
          have hker : LinearMap.ker ψ = W_H := by
            ext a
            simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, W_H,
              Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
              Subtype.forall, ψ]
            rfl
          have hrk := LinearMap.finrank_range_add_finrank_ker ψ
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
            Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one] at hrk
          change Module.finrank (ZMod 2) L_H + H.codim = N at hrk
          omega
        -- Hence `H.codim = W` and `H.points = H_dom.image φ`!
        have hHcod : H.codim = W := by
          have h1 : 2 ^ (d + k) ≤ 2 ^ (N - H.codim) := by rw [← H.card_points]; exact hHcard_ge
          have h2 : d + k ≤ N - H.codim :=
            (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
          have := H.codim_le
          omega
        have hHeq : H_dom.image φ = H.points :=
          Finset.eq_of_subset_of_card_le hHimg_sub (by
            rw [H.card_points, hHcod, Finset.card_image_of_injective _ hφ_inj, hHdom_card]
            have : N - W = d + k := by omega
            rw [this])
        -- Every `φ (y', z') ∈ H` with `y' ≠ y` has `wt y' < w`, so it is in `promClosure`.
        have hmiss_sub : H.points \ promClosure W d B ⊆
            (Finset.univ : Finset (Fin k → ZMod 2)).image (fun z' => φ (y, z')) := by
          intro x hx
          have hxH : x ∈ H_dom.image φ := hHeq.symm ▸ (Finset.mem_sdiff.mp hx).1
          have hxnot : x ∉ promClosure W d B := (Finset.mem_sdiff.mp hx).2
          rcases Finset.mem_image.mp hxH with ⟨⟨y', z'⟩, hdom, rfl⟩
          by_cases hy'y : y' = y
          · subst hy'y; exact Finset.mem_image_of_mem _ (Finset.mem_univ z')
          · -- Show `wt y' < w`: `y'` agrees with `y` outside `I`, and on `I ⊆ supp(y)`, `y i = 1`,
            -- so `y' ≠ y` forces some `i₀ ∈ I` with `y' i₀ = 0`!
            have hy'_out : ∀ i ∉ I, y' i = y i :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hdom).1).2
            have hsub_supp : Finset.univ.filter (fun i => y' i ≠ 0) ⊂
                Finset.univ.filter (fun i => y i ≠ 0) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => hy'y ?_⟩
              · rw [Finset.mem_filter] at hi ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                by_cases hI : i ∈ I
                · exact (Finset.mem_filter.mp (hIsub hI)).2
                · rw [← hy'_out i hI]; exact hi.2
              · funext i
                have hi : y' i ≠ 0 ↔ y i ≠ 0 := by
                  have := Finset.ext_iff.mp heq i; simpa using this
                rcases zmod2_cases (y' i) with h1 | h1 <;> rcases zmod2_cases (y i) with h2 | h2 <;>
                  simp_all
            have hwt_lt : wt y' < w := hwy ▸ Finset.card_lt_card hsub_supp
            exact absurd (ih (wt y') hwt_lt y' rfl z') hxnot
        have hmiss_card : (H.points \ promClosure W d B).card ≤ 2 ^ k := by
          calc (H.points \ promClosure W d B).card
              ≤ ((Finset.univ : Finset (Fin k → ZMod 2)).image (fun z' => φ (y, z'))).card :=
                Finset.card_le_card hmiss_sub
            _ ≤ (Finset.univ : Finset (Fin k → ZMod 2)).card := Finset.card_image_le
            _ = 2 ^ k := by simp [Fintype.card_pi, ZMod.card]
        have hdens : 2 ^ d * (H.points \ promClosure W d B).card ≤ H.points.card := by
          rw [H.card_points, hHcod]
          have hNW : N - W = d + k := by omega
          rw [hNW, pow_add]
          exact Nat.mul_le_mul_left _ hmiss_card
        have hHU : H.points ⊆ promClosure W d B :=
          promClosure_isPromClosed W d B H (le_of_eq hHcod) hdens
        exact hHU H.x₀_mem_points
  refine ⟨B, hBcard, fun x hx => ?_⟩
  obtain ⟨⟨y, z⟩, rfl⟩ := hφ_surj x hx
  exact hind (wt y) y rfl z

/-- Every affine subspace `E` of codim `≥ r` is contained in an affine subspace `E'` of exact
codim `r` (by taking an `r`-dimensional submodule of `E.W`). -/
lemma exists_codim_eq_superset {N r : ℕ} (E : AffSub N) (hge : r ≤ E.codim) :
    ∃ E' : AffSub N, E'.codim = r ∧ E.points ⊆ E'.points := by
  classical
  let b := Module.finBasis (ZMod 2) E.W
  let W' : Submodule (ZMod 2) (Fin N → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun i : Fin r => (b ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1))
  have hW'le : W' ≤ E.W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
  have hli : LinearIndependent (ZMod 2)
      (fun i : Fin r => (b ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1) := by
    have h1 : LinearIndependent (ZMod 2)
        (fun i : Fin r => b ⟨i.1, lt_of_lt_of_le i.2 hge⟩) :=
      b.linearIndependent.comp (fun i : Fin r => ⟨i.1, lt_of_lt_of_le i.2 hge⟩)
        (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
    exact h1.map' E.W.subtype (Submodule.ker_subtype E.W)
  have hcod : Module.finrank (ZMod 2) W' = r := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨⟨W', E.x₀⟩, hcod, fun x hx => AffSub.mem_points.mpr fun a ha =>
    AffSub.mem_points.mp hx a (hW'le ha)⟩

/-- **MAIN PURE-MATH THEOREM (Arbitrary-`N` Capped Subspace-Promotion Lower Bound):**
Let `N ≥ W + d` (`N ≥ 1`), `r ≤ W`, and let `E : Fin K → AffSub N` be any `K` affine subspaces
of codimension `≥ r` whose Capped `(1 - 2^{-d})`-Promotion closure (codim cap `W`) equals all
of `𝔽₂^N`. Then (with **zero `N`-dependence** and **zero constant loss**!):
`∑ t ∈ Finset.range d, choose (W + d) t ≤ K * ∑ t ∈ Finset.range d, choose (W - r + d) t`. -/
theorem subspace_promotion_lower_bound {N W d r K : ℕ}
    (hN : 0 < N) (hNWd : W + d ≤ N) (hrW : r ≤ W)
    (E : Fin K → AffSub N) (hcod : ∀ j : Fin K, r ≤ (E j).codim)
    (hfull : promClosure W d (Finset.univ.biUnion fun j => (E j).points) = Finset.univ) :
    (∑ t ∈ Finset.range d, Nat.choose (W + d) t) ≤
      K * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t) := by
  classical
  -- Enlarge each `E j` to codim-`r` superset `E' j`, then take its lifted Hamming-ball seed `B j`.
  have hseed : ∀ j : Fin K, ∃ B : Finset (Fin N → ZMod 2),
      B.card = 2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t) ∧
      (E j).points ⊆ promClosure W d B := by
    intro j
    obtain ⟨E', hcod', hsub'⟩ := exists_codim_eq_superset (E j) (hcod j)
    obtain ⟨B, hBcard, hBcov⟩ := exists_subspace_lifted_seed hNWd hrW E' hcod'
    exact ⟨B, hBcard, hsub'.trans hBcov⟩
  choose B hBcard hBcov using hseed
  let Btot : Finset (Fin N → ZMod 2) := Finset.univ.biUnion B
  have hBtot_full : promClosure W d Btot = Finset.univ := by
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    rw [← hfull]
    have hsub : (Finset.univ.biUnion fun j => (E j).points) ⊆ promClosure W d Btot := by
      refine Finset.biUnion_subset.mpr fun j _ => ?_
      exact (hBcov j).trans (promClosure_mono (Finset.subset_biUnion_of_mem B (Finset.mem_univ j)))
    exact (promClosure_mono hsub).trans (by rw [promClosure_idem])
  have hlb := point_promotion_lower_bound hN hNWd Btot hBtot_full
  have hub : Btot.card ≤
      K * (2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t)) := by
    calc Btot.card
        ≤ ∑ j : Fin K, (B j).card := Finset.card_biUnion_le
      _ = ∑ _j : Fin K,
            2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t) :=
          Finset.sum_congr rfl fun j _ => hBcard j
      _ = K * (2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t)) := by
          simp
  have hmul : 2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W + d) t) ≤
      2 ^ (N - (W + d)) * (K * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t)) := by
    calc 2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W + d) t)
        ≤ Btot.card := hlb
      _ ≤ K * (2 ^ (N - (W + d)) * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t)) := hub
      _ = 2 ^ (N - (W + d)) * (K * (∑ t ∈ Finset.range d, Nat.choose (W - r + d) t)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end DagResXorSuperpoly
