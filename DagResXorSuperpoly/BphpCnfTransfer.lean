/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import DagResXorSuperpoly.BphpGeneralDagSuperpoly

/-!
# Transfer to the Standard CNF Encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`

`BphpDagResXor` (in `BphpGeneralDagQuadratic.lean`) models Unrestricted General `DAG Res(⊕)`
refutations of the **bundled** collision-axiom encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`, whose axioms are
the codimension-`ℓ` collision subspaces `A_{p, q} = {x | x p = x q}` (`p ≠ q`).

In the **standard CNF** encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`, each collision is split across all
`2^ℓ` holes into width-`2ℓ` clauses forbidding `x p = v ∧ x q = v`, whose falsifying affine
subspaces are the codimension-`2ℓ` subspaces:

  `A_{p, q, v} = {x | x p = v ∧ x q = v}`   (`p ≠ q`, `v ∈ 𝔽₂^ℓ`).

Because `A_{p, q, v} ⊆ A_{p, q}`, every standard-CNF leaf is a single `weak_step` from its
corresponding bundled collision axiom `A_{p, q}`. Thus every standard-CNF `DAG Res(⊕)` refutation
`P : BphpCnfDagResXor ell` of size `S` compiles constructively (`BphpCnfDagResXor.toBundled`) into
a bundled-collision refutation of exact size `2 * S` — **a multiplicative factor of `2`, NOT an
additive `C(n + 1, 2)` overhead** (only collision pairs actually used in `P` are introduced).

Consequently, every lower bound proved for bundled `BphpDagResXor` transfers immediately to
standard CNF `BphpCnfDagResXor`:

1. **Quadratic lower bound (`bphp_cnf_dag_res_xor_quadratic_lb`):**
   For every `ℓ ≥ 24` and every `P : BphpCnfDagResXor ℓ`, `2^ℓ * (2^ℓ + 1) ≤ 548 * P.size`.
2. **Exact binomial lower bound (`bphp_cnf_dag_res_xor_binom_lb`):**
   For every `ℓ ≥ 240` and every `P : BphpCnfDagResXor ℓ`,
   `∑ i < d, choose (W_prom + d) i ≤ (2 * P.size) * ∑ i < d, choose (Δ + d) i`.
3. **Explicit `n^{Ω(log log n)}` bound (`bphp_cnf_dag_res_xor_superpoly_explicit`):**
   For every `ℓ ≥ 240`, `q * (Δ + d) ≤ W_prom + 1`, and `P : BphpCnfDagResXor ℓ`,
   `q ^ (d - 1) ≤ 2 * d * P.size`.
4. **Unconditional superpolynomial lower bound (`bphp_cnf_dag_res_xor_superpoly`):**
   For every `C : ℕ`, there exists `ℓ₀ : ℕ` such that for all `ℓ ≥ ℓ₀` and every
   `P : BphpCnfDagResXor ℓ`, `(2 ^ ℓ) ^ C ≤ P.size`.
-/

namespace DagResXorSuperpoly

open scoped BigOperators

/-! ### Part 1: Standard CNF Clauses for `BPHP(2^ℓ + 1 → 2^ℓ)` -/

/-- Defining linear subspace of the standard CNF clause forbidding `x p = v ∧ x q = v`. -/
def bphpCnfW {ell : ℕ} (p q : Fin (2 ^ ell + 1)) : Submodule (ZMod 2) (BphpVec ell) :=
  Submodule.span (ZMod 2)
    (Set.range (fun b : Fin ell => bphpBasisVec p b) ∪
      Set.range (fun b : Fin ell => bphpBasisVec q b))

/-- Falsifying affine subspace `A_{p, q, v} = {x | x p = v ∧ x q = v}` of the standard CNF
clause for pigeons `p ≠ q` and hole `v ∈ 𝔽₂^ℓ`. -/
def bphpCnfAff {ell : ℕ} (p q : Fin (2 ^ ell + 1)) (v : BphpHole ell) : BphpAff ell :=
  ⟨bphpCnfW p q, fun _ => v⟩

lemma bphpCnfAff_mem_iff {ell : ℕ} (p q : Fin (2 ^ ell + 1)) (v : BphpHole ell)
    (x : BphpVec ell) :
    (bphpCnfAff p q v).mem x ↔ x p = v ∧ x q = v := by
  constructor
  · intro h
    constructor <;> funext b
    · have hmem : bphpBasisVec p b ∈ (bphpCnfAff p q v).W :=
        Submodule.subset_span (Or.inl ⟨b, rfl⟩)
      have h0 := h _ hmem
      change bphpDot (bphpBasisVec p b) x = bphpDot (bphpBasisVec p b) (fun _ => v) at h0
      rw [bphpDot_basisVec, bphpDot_basisVec] at h0
      exact h0
    · have hmem : bphpBasisVec q b ∈ (bphpCnfAff p q v).W :=
        Submodule.subset_span (Or.inr ⟨b, rfl⟩)
      have h0 := h _ hmem
      change bphpDot (bphpBasisVec q b) x = bphpDot (bphpBasisVec q b) (fun _ => v) at h0
      rw [bphpDot_basisVec, bphpDot_basisVec] at h0
      exact h0
  · rintro ⟨hp, hq⟩ a ha
    change bphpDot a x = bphpDot a (fun _ => v)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · rw [bphpDot_basisVec, bphpDot_basisVec, hp]
      · rw [bphpDot_basisVec, bphpDot_basisVec, hq]
    · rw [bphpDot_zero_left, bphpDot_zero_left]
    · intro u w _ _ hu hw
      rw [bphpDot_add_left, bphpDot_add_left, hu, hw]
    · intro c u _ hu
      rw [bphpDot_smul_left, bphpDot_smul_left, hu]

/-- Every standard CNF clause `A_{p, q, v}` is a semantic weakening of the bundled
collision axiom `A_{p, q}`: `A_{p, q, v} ⊆ A_{p, q}`. -/
lemma bphpCnfAff_subset_axiom {ell : ℕ} (p q : Fin (2 ^ ell + 1)) (v : BphpHole ell)
    (x : BphpVec ell) (hx : (bphpCnfAff p q v).mem x) :
    (bphpAxiomAff p q).mem x := by
  rw [bphpCnfAff_mem_iff] at hx
  rw [bphpAxiomAff_mem_iff]
  exact hx.1.trans hx.2.symm

/-! ### Part 2: Unrestricted General `DAG Res(⊕)` on Standard CNF `BPHP` -/

/-- Rule justifying node `i` in an **Unrestricted General `DAG Res(⊕)`** refutation of the
standard CNF encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`. -/
inductive BphpCnfRule {ell : ℕ} (S : ℕ) (nodes : Fin S → BphpAff ell) (i : Fin S) : Type
  | cnf_axiom_step (p q : Fin (2 ^ ell + 1)) (v : BphpHole ell) (hpq : p ≠ q)
      (heq : nodes i = bphpCnfAff p q v) : BphpCnfRule S nodes i
  | weak_step (u : Fin S) (hu : u.val < i.val)
      (hsub : ∀ x, (nodes i).mem x → (nodes u).mem x) : BphpCnfRule S nodes i
  | res_step (u₁ u₂ : Fin S) (hu₁ : u₁.val < i.val) (hu₂ : u₂.val < i.val)
      (a : BphpVec ell)
      (hW₁ : (nodes u₁).W = (nodes i).W ⊔ Submodule.span (ZMod 2) {a})
      (hW₂ : (nodes u₂).W = (nodes i).W ⊔ Submodule.span (ZMod 2) {a})
      (hcov : ∀ x, (nodes i).mem x → (nodes u₁).mem x ∨ (nodes u₂).mem x) :
      BphpCnfRule S nodes i

/-- An **Unrestricted General `DAG Res(⊕)`** refutation of the standard CNF encoding of
`BPHP(2^ℓ + 1 → 2^ℓ)` of size `S`. -/
structure BphpCnfDagResXor (ell : ℕ) where
  size : ℕ
  nodes : Fin size → BphpAff ell
  rule : ∀ i : Fin size, BphpCnfRule size nodes i
  root : Fin size
  is_root : nodes root = bphpRootAff ell

/-! ### Part 3: Factor-2 Simulation by Bundled-Collision `BphpDagResXor` -/

private def dummyP0 (ell : ℕ) : Fin (2 ^ ell + 1) :=
  ⟨0, Nat.succ_pos _⟩

private def dummyP1 (ell : ℕ) : Fin (2 ^ ell + 1) :=
  ⟨1, by
    have h1 : 1 ≤ 2 ^ ell := Nat.one_le_two_pow
    omega⟩

private lemma dummyP0_ne_dummyP1 (ell : ℕ) : dummyP0 ell ≠ dummyP1 ell := by
  intro h
  have := congrArg Fin.val h
  simp [dummyP0, dummyP1] at this

private def toBundledNodes {ell : ℕ} (P : BphpCnfDagResXor ell) :
    Fin (2 * P.size) → BphpAff ell := fun j =>
  if hj : j.val < P.size then
    match P.rule ⟨j.val, hj⟩ with
    | .cnf_axiom_step p q _ _ _ => bphpAxiomAff p q
    | _ => bphpAxiomAff (dummyP0 ell) (dummyP1 ell)
  else
    P.nodes ⟨j.val - P.size, by omega⟩

private def toBundledRule {ell : ℕ} (P : BphpCnfDagResXor ell) (j : Fin (2 * P.size)) :
    BphpRule (2 * P.size) (toBundledNodes P) j :=
  if hj : j.val < P.size then
    match hr : P.rule ⟨j.val, hj⟩ with
    | .cnf_axiom_step p q _ hpq _ =>
        .axiom_step p q hpq (by simp [toBundledNodes, hj, hr])
    | .weak_step _ _ _ =>
        .axiom_step (dummyP0 ell) (dummyP1 ell) (dummyP0_ne_dummyP1 ell)
          (by simp [toBundledNodes, hj, hr])
    | .res_step _ _ _ _ _ _ _ _ =>
        .axiom_step (dummyP0 ell) (dummyP1 ell) (dummyP0_ne_dummyP1 ell)
          (by simp [toBundledNodes, hj, hr])
  else
    let i : Fin P.size := ⟨j.val - P.size, by omega⟩
    match hr : P.rule i with
    | .cnf_axiom_step p q v _ heq =>
        let u : Fin (2 * P.size) := ⟨i.val, by omega⟩
        .weak_step u (by dsimp [u, i]; omega) (fun x hx => by
          have hnode_j : toBundledNodes P j = P.nodes i := by
            simp [toBundledNodes, hj, i]
          have hnode_u : toBundledNodes P u = bphpAxiomAff p q := by
            have hu_lt : u.val < P.size := i.isLt
            simp [toBundledNodes, hu_lt, u, hr]
          rw [hnode_j, heq] at hx
          rw [hnode_u]
          exact bphpCnfAff_subset_axiom p q v x hx)
    | .weak_step u hu hsub =>
        let u' : Fin (2 * P.size) := ⟨P.size + u.val, by omega⟩
        .weak_step u' (by dsimp [u', i] at hu ⊢; omega) (fun x hx => by
          have hnode_j : toBundledNodes P j = P.nodes i := by
            simp [toBundledNodes, hj, i]
          have hnode_u' : toBundledNodes P u' = P.nodes u := by
            have hnot : ¬ (u'.val < P.size) := by dsimp [u']; omega
            simp [toBundledNodes, hnot, u']
          rw [hnode_j] at hx
          rw [hnode_u']
          exact hsub x hx)
    | .res_step u₁ u₂ hu₁ hu₂ a hW₁ hW₂ hcov =>
        let u₁' : Fin (2 * P.size) := ⟨P.size + u₁.val, by omega⟩
        let u₂' : Fin (2 * P.size) := ⟨P.size + u₂.val, by omega⟩
        have hnode_j : toBundledNodes P j = P.nodes i := by
          simp [toBundledNodes, hj, i]
        have hnode_u₁' : toBundledNodes P u₁' = P.nodes u₁ := by
          have hnot : ¬ (u₁'.val < P.size) := by dsimp [u₁']; omega
          simp [toBundledNodes, hnot, u₁']
        have hnode_u₂' : toBundledNodes P u₂' = P.nodes u₂ := by
          have hnot : ¬ (u₂'.val < P.size) := by dsimp [u₂']; omega
          simp [toBundledNodes, hnot, u₂']
        .res_step u₁' u₂' (by dsimp [u₁', i] at hu₁ ⊢; omega) (by dsimp [u₂', i] at hu₂ ⊢; omega) a
          (by rw [hnode_u₁', hnode_j]; exact hW₁)
          (by rw [hnode_u₂', hnode_j]; exact hW₂)
          (fun x hx => by
            rw [hnode_j] at hx
            rw [hnode_u₁', hnode_u₂']
            exact hcov x hx)

/-- **Factor-2 Simulation (`BphpCnfDagResXor.toBundled`):**
Every Unrestricted General `DAG Res(⊕)` refutation `P` of the standard CNF encoding of
`BPHP(2^ℓ + 1 → 2^ℓ)` compiles into a refutation of the bundled collision-axiom encoding of
exact size `2 * P.size`. -/
def BphpCnfDagResXor.toBundled {ell : ℕ} (P : BphpCnfDagResXor ell) : BphpDagResXor ell where
  size := 2 * P.size
  nodes := toBundledNodes P
  rule := toBundledRule P
  root := ⟨P.size + P.root.val, by omega⟩
  is_root := by
    have hnot : ¬ (P.size + P.root.val < P.size) := by omega
    simp [toBundledNodes, hnot, P.is_root]

lemma BphpCnfDagResXor.toBundled_size {ell : ℕ} (P : BphpCnfDagResXor ell) :
    P.toBundled.size = 2 * P.size := rfl

/-! ### Part 4: Transferred Lower Bounds for Standard CNF `BPHP(2^ℓ + 1 → 2^ℓ)` -/

/-- **Quadratic Lower Bound for Standard CNF `BPHP(2^ℓ + 1 → 2^ℓ)`:**
For every `ℓ ≥ 24` and every Unrestricted General `DAG Res(⊕)` refutation `P` of the standard
CNF encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`:
  `548 * P.size ≥ 2^ℓ * (2^ℓ + 1)`. -/
theorem bphp_cnf_dag_res_xor_quadratic_lb {ell : ℕ} (hell : 24 ≤ ell)
    (P : BphpCnfDagResXor ell) :
    2 ^ ell * (2 ^ ell + 1) ≤ 548 * P.size := by
  have h := bphp_general_dag_res_xor_quadratic_lb hell P.toBundled
  rw [BphpCnfDagResXor.toBundled_size] at h
  omega

/-- **Exact Binomial Lower Bound for Standard CNF `BPHP(2^ℓ + 1 → 2^ℓ)`:**
For every `ℓ ≥ 240` and every Unrestricted General `DAG Res(⊕)` refutation `P` of the standard
CNF encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`:
  `∑ i < d, choose (W_prom + d) i ≤ (2 * P.size) * ∑ i < d, choose (Δ + d) i`. -/
theorem bphp_cnf_dag_res_xor_binom_lb {ell : ℕ} (hell : 240 ≤ ell)
    (P : BphpCnfDagResXor ell) :
    ∑ i ∈ Finset.range (bphpD ell), Nat.choose (bphpWProm ell + bphpD ell) i ≤
      (2 * P.size) * ∑ i ∈ Finset.range (bphpD ell), Nat.choose (bphpDelta ell + bphpD ell) i := by
  have h := bphp_general_dag_res_xor_binom_lb hell P.toBundled
  simpa [BphpCnfDagResXor.toBundled_size] using h

/-- **Explicit `n^{Ω(log log n)}` Lower Bound for Standard CNF `BPHP(2^ℓ + 1 → 2^ℓ)`:**
For every `ℓ ≥ 240`, every `q` with `q * (Δ + d) ≤ W_prom + 1`, and every Unrestricted General
`DAG Res(⊕)` refutation `P` of the standard CNF encoding of `BPHP(2^ℓ + 1 → 2^ℓ)`:
  `q ^ (d - 1) ≤ 2 * d * P.size`. -/
theorem bphp_cnf_dag_res_xor_superpoly_explicit {ell q : ℕ} (hell : 240 ≤ ell)
    (hq : q * (bphpDelta ell + bphpD ell) ≤ bphpWProm ell + 1)
    (P : BphpCnfDagResXor ell) :
    q ^ (bphpD ell - 1) ≤ 2 * bphpD ell * P.size := by
  have h := bphp_general_dag_res_xor_superpoly_explicit hell hq P.toBundled
  rw [BphpCnfDagResXor.toBundled_size] at h
  linarith

/-- **Unconditional Superpolynomial Lower Bound for Standard CNF `BPHP(2^ℓ + 1 → 2^ℓ)`:**
For **every** constant polynomial degree `C : ℕ`, there exists `ℓ₀ : ℕ` such that for all `ℓ ≥ ℓ₀`
and **every** Unrestricted General `DAG Res(⊕)` refutation `P` of the standard CNF encoding of
`BPHP(2^ℓ + 1 → 2^ℓ)`:
  `(2 ^ ℓ) ^ C ≤ P.size`. -/
theorem bphp_cnf_dag_res_xor_superpoly (C : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell → ∀ P : BphpCnfDagResXor ell,
      (2 ^ ell) ^ C ≤ P.size := by
  obtain ⟨ell₀, h⟩ := bphp_general_dag_res_xor_superpoly (C + 1)
  refine ⟨max 1 ell₀, fun ell hell P => ?_⟩
  have h1 : 1 ≤ ell := le_trans (le_max_left _ _) hell
  have h2 : ell₀ ≤ ell := le_trans (le_max_right _ _) hell
  have hlb := h ell h2 P.toBundled
  rw [BphpCnfDagResXor.toBundled_size] at hlb
  have htwo : 2 ≤ 2 ^ ell := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) h1
  have hmul : 2 * (2 ^ ell) ^ C ≤ 2 * P.size := by
    calc 2 * (2 ^ ell) ^ C
        ≤ 2 ^ ell * (2 ^ ell) ^ C := Nat.mul_le_mul_right _ htwo
      _ = (2 ^ ell) ^ (C + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 * P.size := hlb
  omega

end DagResXorSuperpoly
