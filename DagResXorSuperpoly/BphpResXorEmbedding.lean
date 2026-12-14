/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import DagResXorSuperpoly.BphpGeneralDagSuperpoly

/-!
# Standard `Res(⊕)` embeds into `BphpDagResXor`

`BphpDagResXor` (in `BphpGeneralDagQuadratic.lean`) is a semantic model: lines are affine subspaces
(falsifying sets), axioms are the collision subspaces `{x | x p = x q}`, and resolution is stated
with equal premise directions. This file closes the gap to the textbook system.

* `StdResXorRefutation ell`: a **syntactic** DAG-like `Res(⊕)` refutation of the **CNF** encoding of
  `BPHP(2^ℓ + 1 → 2^ℓ)`. Lines are linear clauses (lists of linear literals `⟨f, x⟩ = c`), and the
  rules are:
  - CNF axioms `C_{p,q,h}` (pigeons `p ≠ q` both in hole `h`);
  - the resolution rule from `C ∨ (f = 0)` and `D ∨ (f = 1)` to `C ∨ D`, stated with
    membership, so any conclusion containing `C ∪ D` is allowed;
  - semantic weakening.
  The refutation ends in the empty clause.
* `stdResXor_embed`: every such refutation of size `S` yields a `BphpDagResXor` of size `3 S`.
* `bphp_std_res_xor_superpoly`: for every `C`, all large `ℓ`, every standard refutation has
  size `≥ n^C` (with `n = 2^ℓ`).
-/

namespace DagResXorSuperpoly

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

/-! ### Part 1: linear clauses and the standard proof system -/

/-- A linear literal `⟨f, x⟩ = c`. -/
abbrev LinLit (ell : ℕ) := BphpVec ell × ZMod 2

/-- A linear clause: a disjunction of linear literals. -/
abbrev LinClause (ell : ℕ) := List (LinLit ell)

/-- `x` falsifies the clause `C`: every literal of `C` is false at `x`. -/
def LinClause.Falsifies {ell : ℕ} (C : LinClause ell) (x : BphpVec ell) : Prop :=
  ∀ l ∈ C, bphpDot l.1 x ≠ l.2

/-- The `BPHP` CNF clause `C_{p,q,h} = ⋁_b (x_{p,b} ≠ h_b) ∨ ⋁_b (x_{q,b} ≠ h_b)`, written with the
literals `x_{p,b} = h_b + 1`. It is falsified exactly when pigeons `p` and `q` both sit in
hole `h`. -/
def bphpCnfClause {ell : ℕ} (p q : Fin (2 ^ ell + 1)) (h : BphpHole ell) : LinClause ell :=
  (List.finRange ell).map (fun b => (bphpBasisVec p b, h b + 1)) ++
    (List.finRange ell).map (fun b => (bphpBasisVec q b, h b + 1))

/-- Rule justifying line `i` of a standard `Res(⊕)` refutation of the `BPHP` CNF. -/
inductive StdResXorRule {ell : ℕ} (S : ℕ) (lines : Fin S → LinClause ell) (i : Fin S) : Type
  | axiom_step (p q : Fin (2 ^ ell + 1)) (hpq : p ≠ q) (h : BphpHole ell)
      (heq : lines i = bphpCnfClause p q h) : StdResXorRule S lines i
  | weak_step (u : Fin S) (hu : u.val < i.val)
      (himp : ∀ x, (lines i).Falsifies x → (lines u).Falsifies x) : StdResXorRule S lines i
  | res_step (u₁ u₂ : Fin S) (hu₁ : u₁.val < i.val) (hu₂ : u₂.val < i.val) (f : BphpVec ell)
      (h₁ : ∀ l ∈ lines u₁, l ∈ lines i ∨ l = (f, 0))
      (h₂ : ∀ l ∈ lines u₂, l ∈ lines i ∨ l = (f, 1)) : StdResXorRule S lines i

/-- A standard DAG-like `Res(⊕)` refutation of `BPHP(2^ℓ + 1 → 2^ℓ)` with `size` lines. -/
structure StdResXorRefutation (ell : ℕ) where
  size : ℕ
  lines : Fin size → LinClause ell
  rule : ∀ i : Fin size, StdResXorRule size lines i
  root : Fin size
  is_root : lines root = []

/-! ### Part 2: affine subspaces attached to clauses -/

lemma zmod2_eq_of_ne_of_ne {a b c : ZMod 2} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  revert a b c; decide

lemma zmod2_eq_of_ne_add_one {a c : ZMod 2} (ha : a ≠ c + 1) : a = c := by
  revert a c; decide

/-- Membership in the affine subspace `(span T, x₀)` is checked on the generators `T`. -/
lemma bphpAff_span_mem_iff {ell : ℕ} (T : Set (BphpVec ell)) (x₀ x : BphpVec ell) :
    (⟨Submodule.span (ZMod 2) T, x₀⟩ : BphpAff ell).mem x ↔
      ∀ f ∈ T, bphpDot f x = bphpDot f x₀ := by
  constructor
  · intro h f hf
    exact h f (Submodule.subset_span hf)
  · intro h a ha
    change a ∈ Submodule.span (ZMod 2) T at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro f hf; exact h f hf
    · simp [bphpDot_zero_left]
    · intro u v _ _ hu hv
      rw [bphpDot_add_left, bphpDot_add_left, hu, hv]
    · intro c u _ hu
      rw [bphpDot_smul_left, bphpDot_smul_left, hu]

/-- The linear forms occurring in a clause. -/
def clauseForms {ell : ℕ} (C : LinClause ell) : Set (BphpVec ell) := {f | ∃ c, (f, c) ∈ C}

/-- Direction of the falsifying set of `C`. -/
def clauseW {ell : ℕ} (C : LinClause ell) : Submodule (ZMod 2) (BphpVec ell) :=
  Submodule.span (ZMod 2) (clauseForms C)

/-- Base point of the falsifying set of `C` (`0` if possible, which makes the root canonical). -/
def clauseBase {ell : ℕ} (C : LinClause ell) : BphpVec ell :=
  if C.Falsifies 0 then 0 else if h : ∃ x, C.Falsifies x then Classical.choose h else 0

lemma clauseBase_falsifies {ell : ℕ} {C : LinClause ell} (hne : ∃ x, C.Falsifies x) :
    C.Falsifies (clauseBase C) := by
  unfold clauseBase
  split_ifs with h0
  · exact h0
  · exact Classical.choose_spec hne

/-- The falsifying set of a clause as a `BphpAff` (meaningful when it is nonempty). -/
def clauseAff {ell : ℕ} (C : LinClause ell) : BphpAff ell := ⟨clauseW C, clauseBase C⟩

/-- Two points falsifying `C` agree on every form of `C`. -/
lemma dot_eq_of_falsifies {ell : ℕ} {C : LinClause ell} {x y : BphpVec ell}
    (hx : C.Falsifies x) (hy : C.Falsifies y) : ∀ f ∈ clauseForms C, bphpDot f x = bphpDot f y := by
  rintro f ⟨c, hc⟩
  exact zmod2_eq_of_ne_of_ne (hx _ hc) (hy _ hc)

/-- A point agreeing with a falsifying point on every form of `C` falsifies `C`. -/
lemma falsifies_of_dot_eq {ell : ℕ} {C : LinClause ell} {x y : BphpVec ell}
    (hy : C.Falsifies y) (h : ∀ f ∈ clauseForms C, bphpDot f x = bphpDot f y) : C.Falsifies x := by
  intro l hl
  have := h l.1 ⟨l.2, hl⟩
  rw [this]
  exact hy l hl

lemma clauseAff_mem_iff {ell : ℕ} {C : LinClause ell} (hne : ∃ x, C.Falsifies x)
    (x : BphpVec ell) : (clauseAff C).mem x ↔ C.Falsifies x := by
  have hb := clauseBase_falsifies hne
  unfold clauseAff clauseW
  rw [bphpAff_span_mem_iff]
  constructor
  · intro h; exact falsifies_of_dot_eq hb h
  · intro hx; exact dot_eq_of_falsifies hx hb

/-- One half `{x ∈ F(C) | ⟨f, x⟩ = b}` of the falsifying set, with direction `W_C ⊔ ⟨f⟩`. -/
def halfAff {ell : ℕ} (C : LinClause ell) (f : BphpVec ell) (b : ZMod 2)
    (h : ∃ x, C.Falsifies x ∧ bphpDot f x = b) : BphpAff ell :=
  ⟨clauseW C ⊔ Submodule.span (ZMod 2) {f}, Classical.choose h⟩

lemma halfAff_mem_iff {ell : ℕ} (C : LinClause ell) (f : BphpVec ell) (b : ZMod 2)
    (h : ∃ x, C.Falsifies x ∧ bphpDot f x = b) (x : BphpVec ell) :
    (halfAff C f b h).mem x ↔ C.Falsifies x ∧ bphpDot f x = b := by
  obtain ⟨hy, hyb⟩ := Classical.choose_spec h
  unfold halfAff clauseW
  rw [← Submodule.span_union, bphpAff_span_mem_iff]
  constructor
  · intro hall
    refine ⟨falsifies_of_dot_eq hy fun g hg => hall g (Or.inl hg), ?_⟩
    rw [hall f (Or.inr rfl), hyb]
  · rintro ⟨hx, hxb⟩ g hg
    rcases hg with hg | hg
    · exact dot_eq_of_falsifies hx hy g hg
    · rw [Set.mem_singleton_iff] at hg
      rw [hg, hxb, hyb]

lemma bphpCnfClause_falsifies {ell : ℕ} {p q : Fin (2 ^ ell + 1)} {h : BphpHole ell}
    {x : BphpVec ell} (hx : (bphpCnfClause p q h).Falsifies x) : x p = h ∧ x q = h := by
  constructor
  · funext b
    have hmem : (bphpBasisVec p b, h b + 1) ∈ bphpCnfClause p q h := by
      unfold bphpCnfClause
      exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
    have := hx _ hmem
    rw [bphpDot_basisVec] at this
    exact zmod2_eq_of_ne_add_one this
  · funext b
    have hmem : (bphpBasisVec q b, h b + 1) ∈ bphpCnfClause p q h := by
      unfold bphpCnfClause
      exact List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
    have := hx _ hmem
    rw [bphpDot_basisVec] at this
    exact zmod2_eq_of_ne_add_one this

/-- Premise `u` of a resolution step is falsified on the matching half of the conclusion. -/
lemma falsifies_premise {ell : ℕ} {Ci Cu : LinClause ell} {f : BphpVec ell} {b : ZMod 2}
    (hsub : ∀ l ∈ Cu, l ∈ Ci ∨ l = (f, b)) {x : BphpVec ell}
    (hx : Ci.Falsifies x) (hfx : bphpDot f x = b + 1) : Cu.Falsifies x := by
  intro l hl
  rcases hsub l hl with h | h
  · exact hx l h
  · subst h
    change bphpDot f x ≠ b
    rw [hfx]
    have key : ∀ c : ZMod 2, c + 1 ≠ c := by decide
    exact key b

/-! ### Part 3: the embedding -/

lemma bphp_pigeon_zero_ne_one (ell : ℕ) : (0 : Fin (2 ^ ell + 1)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  have hpos : 1 < 2 ^ ell + 1 := by have := Nat.one_le_two_pow (n := ell); omega
  simp [Nat.mod_eq_of_lt hpos] at h'

/-- Filler node: an axiom, so it is always justified. -/
def bphpFiller (ell : ℕ) : BphpAff ell := bphpAxiomAff 0 1

variable {ell : ℕ} (P : StdResXorRefutation ell)

/-- Both halves of `F(C)` along `f` are nonempty. -/
def HalvesOK (C : LinClause ell) (f : BphpVec ell) : Prop :=
  (∃ x, C.Falsifies x ∧ bphpDot f x = 1) ∧ (∃ x, C.Falsifies x ∧ bphpDot f x = 0)

/-- Main node of line `i`: its falsifying set, or a filler if that set is empty. -/
def mainNode (i : Fin P.size) : BphpAff ell :=
  if ∃ x, (P.lines i).Falsifies x then clauseAff (P.lines i) else bphpFiller ell

/-- Side node `b` of line `i` (`b = 1` is slot `0`, `b = 0` is slot `1`). -/
def sideNode (i : Fin P.size) (b : ZMod 2) : StdResXorRule P.size P.lines i → BphpAff ell
  | .axiom_step p q _ _ _ => if b = 1 then bphpAxiomAff p q else bphpFiller ell
  | .weak_step _ _ _ => bphpFiller ell
  | .res_step _ _ _ _ f _ _ =>
      if h : HalvesOK (P.lines i) f then
        (if b = 1 then halfAff (P.lines i) f 1 h.1 else halfAff (P.lines i) f 0 h.2)
      else bphpFiller ell

/-- Node at position `n = 3 i + r` of the embedded proof. -/
def nodeAt (n : ℕ) : BphpAff ell :=
  if h : n / 3 < P.size then
    (if n % 3 = 2 then mainNode P ⟨n / 3, h⟩
     else sideNode P ⟨n / 3, h⟩ (if n % 3 = 0 then 1 else 0) (P.rule ⟨n / 3, h⟩))
  else bphpFiller ell

lemma nodeAt_main (i : Fin P.size) : nodeAt P (3 * i.val + 2) = mainNode P i := by
  have h1 : (3 * i.val + 2) / 3 = i.val := by omega
  have h2 : (3 * i.val + 2) % 3 = 2 := by omega
  unfold nodeAt
  simp only [h1, h2, i.isLt, dite_eq_left, ite_true, Fin.eta]

lemma nodeAt_side1 (i : Fin P.size) : nodeAt P (3 * i.val) = sideNode P i 1 (P.rule i) := by
  have h1 : (3 * i.val) / 3 = i.val := by omega
  have h2 : (3 * i.val) % 3 = 0 := by omega
  have key : ∀ j : Fin P.size, j = i → sideNode P j 1 (P.rule j) = sideNode P i 1 (P.rule i) := by
    rintro j rfl; rfl
  unfold nodeAt
  rw [dite_eq_left (by rw [h1]; exact i.isLt)]
  simp only [h2]
  exact key _ (Fin.ext h1)

lemma nodeAt_side0 (i : Fin P.size) : nodeAt P (3 * i.val + 1) = sideNode P i 0 (P.rule i) := by
  have h1 : (3 * i.val + 1) / 3 = i.val := by omega
  have h2 : (3 * i.val + 1) % 3 = 1 := by omega
  have key : ∀ j : Fin P.size, j = i → sideNode P j 0 (P.rule j) = sideNode P i 0 (P.rule i) := by
    rintro j rfl; rfl
  unfold nodeAt
  rw [dite_eq_left (by rw [h1]; exact i.isLt)]
  simp only [h2]
  exact key _ (Fin.ext h1)

/-- Nodes of the embedded proof. -/
def embedNodes : Fin (3 * P.size) → BphpAff ell := fun k => nodeAt P k.val

/-- A main node whose line is falsified somewhere is that line's falsifying set. -/
lemma mainNode_mem_iff {u : Fin P.size} (hne : ∃ x, (P.lines u).Falsifies x) (x : BphpVec ell) :
    (mainNode P u).mem x ↔ (P.lines u).Falsifies x := by
  unfold mainNode
  rw [ite_eq_left hne]
  exact clauseAff_mem_iff hne x

/-- Weakening from a main node: everything falsifying line `u` lies in its main node. -/
lemma mem_main_of_falsifies {u : Fin P.size} {x : BphpVec ell} (hx : (P.lines u).Falsifies x) :
    (nodeAt P (3 * u.val + 2)).mem x := by
  rw [nodeAt_main, mainNode_mem_iff P ⟨x, hx⟩]
  exact hx

/-- The rule for each node of the embedded proof. -/
def embedRule (k : Fin (3 * P.size)) : BphpRule (3 * P.size) (embedNodes P) k := by
  have hk3 : k.val / 3 < P.size := by have := k.isLt; omega
  let i : Fin P.size := ⟨k.val / 3, hk3⟩
  have hiv : i.val = k.val / 3 := rfl
  have hfill : embedNodes P k = bphpFiller ell →
      BphpRule (3 * P.size) (embedNodes P) k := fun h =>
    .axiom_step 0 1 (bphp_pigeon_zero_ne_one ell) h
  by_cases hr2 : k.val % 3 = 2
  · -- Main slot.
    have hnode : embedNodes P k = mainNode P i := by
      change nodeAt P k.val = _
      rw [show k.val = 3 * i.val + 2 by omega]
      exact nodeAt_main P i
    by_cases hne : ∃ x, (P.lines i).Falsifies x
    swap
    · exact hfill (by rw [hnode]; unfold mainNode; rw [ite_eq_right hne])
    have hmem : ∀ x, (embedNodes P k).mem x → (P.lines i).Falsifies x := fun x hx => by
      rw [hnode, mainNode_mem_iff P hne] at hx; exact hx
    cases hρ : P.rule i with
    | axiom_step p q hpq h heq =>
      refine .weak_step ⟨3 * i.val, by omega⟩ (by simp only; omega) fun x hx => ?_
      change (nodeAt P (3 * i.val)).mem x
      rw [nodeAt_side1, hρ]
      simp only [sideNode, ite_true]
      have hf := hmem x hx
      rw [heq] at hf
      obtain ⟨hp, hq⟩ := bphpCnfClause_falsifies hf
      exact (bphpAxiomAff_mem_iff p q x).mpr (hp.trans hq.symm)
    | weak_step u hu himp =>
      refine .weak_step ⟨3 * u.val + 2, by omega⟩ (by simp only; omega) fun x hx => ?_
      exact mem_main_of_falsifies P (himp x (hmem x hx))
    | res_step u₁ u₂ hu₁ hu₂ f h₁ h₂ =>
      by_cases hh : HalvesOK (P.lines i) f
      · refine .res_step ⟨3 * i.val, by omega⟩ ⟨3 * i.val + 1, by omega⟩
          (by simp only; omega) (by simp only; omega) f ?_ ?_ ?_
        · change (nodeAt P (3 * i.val)).W = (embedNodes P k).W ⊔ _
          rw [nodeAt_side1, hρ, hnode]
          simp only [sideNode, dite_eq_left hh, ite_true, mainNode, ite_eq_left hne]
          rfl
        · change (nodeAt P (3 * i.val + 1)).W = (embedNodes P k).W ⊔ _
          rw [nodeAt_side0, hρ, hnode]
          simp only [sideNode, dite_eq_left hh, mainNode, ite_eq_left hne]
          simp only [zero_ne_one, ite_false]
          rfl
        · intro x hx
          have hf := hmem x hx
          change (nodeAt P (3 * i.val)).mem x ∨ (nodeAt P (3 * i.val + 1)).mem x
          rw [nodeAt_side1, nodeAt_side0, hρ]
          simp only [sideNode, dite_eq_left hh, ite_true, zero_ne_one, ite_false]
          rw [halfAff_mem_iff, halfAff_mem_iff]
          rcases zmod2_cases (bphpDot f x) with h0 | h1
          · exact Or.inr ⟨hf, h0⟩
          · exact Or.inl ⟨hf, h1⟩
      · -- One half is empty: plain weakening from the other premise.
        unfold HalvesOK at hh
        rw [not_and_or] at hh
        by_cases hno1 : ¬ ∃ x, (P.lines i).Falsifies x ∧ bphpDot f x = 1
        · refine .weak_step ⟨3 * u₂.val + 2, by omega⟩ (by simp only; omega) fun x hx => ?_
          have hf := hmem x hx
          have hf0 : bphpDot f x = 1 + 1 := by
            rcases zmod2_cases (bphpDot f x) with h0 | h1
            · rw [h0]; decide
            · exact absurd ⟨x, hf, h1⟩ hno1
          exact mem_main_of_falsifies P (falsifies_premise h₂ hf hf0)
        · have hno0 : ¬ ∃ x, (P.lines i).Falsifies x ∧ bphpDot f x = 0 := by
            rcases hh with h | h
            · exact absurd h hno1
            · exact h
          refine .weak_step ⟨3 * u₁.val + 2, by omega⟩ (by simp only; omega) fun x hx => ?_
          have hf := hmem x hx
          have hf1 : bphpDot f x = 0 + 1 := by
            rcases zmod2_cases (bphpDot f x) with h0 | h1
            · exact absurd ⟨x, hf, h0⟩ hno0
            · rw [h1]; decide
          exact mem_main_of_falsifies P (falsifies_premise h₁ hf hf1)
  · -- Side slots `r = 0` (half `f = 1`) and `r = 1` (half `f = 0`).
    by_cases hr0 : k.val % 3 = 0
    · have hnode : embedNodes P k = sideNode P i 1 (P.rule i) := by
        change nodeAt P k.val = _
        rw [show k.val = 3 * i.val by omega]
        exact nodeAt_side1 P i
      cases hρ : P.rule i with
      | axiom_step p q hpq h heq =>
        refine .axiom_step p q hpq ?_
        rw [hnode, hρ]; simp only [sideNode, ite_true]
      | weak_step u hu himp =>
        exact hfill (by rw [hnode, hρ]; rfl)
      | res_step u₁ u₂ hu₁ hu₂ f h₁ h₂ =>
        by_cases hh : HalvesOK (P.lines i) f
        · refine .weak_step ⟨3 * u₁.val + 2, by omega⟩ (by simp only; omega) fun x hx => ?_
          rw [hnode, hρ] at hx
          simp only [sideNode, dite_eq_left hh, ite_true] at hx
          rw [halfAff_mem_iff] at hx
          obtain ⟨hf, hf1⟩ := hx
          exact mem_main_of_falsifies P (falsifies_premise h₁ hf (by rw [hf1]; decide))
        · exact hfill (by rw [hnode, hρ]; simp only [sideNode, dite_eq_right hh])
    · have hnode : embedNodes P k = sideNode P i 0 (P.rule i) := by
        change nodeAt P k.val = _
        rw [show k.val = 3 * i.val + 1 by omega]
        exact nodeAt_side0 P i
      cases hρ : P.rule i with
      | axiom_step p q hpq h heq =>
        exact hfill (by rw [hnode, hρ]; simp only [sideNode, zero_ne_one, ite_false])
      | weak_step u hu himp =>
        exact hfill (by rw [hnode, hρ]; rfl)
      | res_step u₁ u₂ hu₁ hu₂ f h₁ h₂ =>
        by_cases hh : HalvesOK (P.lines i) f
        · refine .weak_step ⟨3 * u₂.val + 2, by omega⟩ (by simp only; omega) fun x hx => ?_
          rw [hnode, hρ] at hx
          simp only [sideNode, dite_eq_left hh, zero_ne_one, ite_false] at hx
          rw [halfAff_mem_iff] at hx
          obtain ⟨hf, hf0⟩ := hx
          exact mem_main_of_falsifies P (falsifies_premise h₂ hf (by rw [hf0]; decide))
        · exact hfill (by rw [hnode, hρ]; simp only [sideNode, dite_eq_right hh])

lemma mainNode_root : mainNode P P.root = bphpRootAff ell := by
  have hne : ∃ x, (P.lines P.root).Falsifies x := ⟨0, by rw [P.is_root]; intro l hl; simp at hl⟩
  unfold mainNode
  rw [ite_eq_left hne, P.is_root]
  have hW : clauseW ([] : LinClause ell) = ⊥ := by
    unfold clauseW clauseForms
    simp
  have hB : clauseBase ([] : LinClause ell) = 0 := by
    unfold clauseBase
    rw [ite_eq_left (by intro l hl; simp at hl)]
  unfold clauseAff bphpRootAff
  rw [hW, hB]

/-- **Embedding:** a standard `Res(⊕)` refutation of the `BPHP` CNF with `S` lines gives a
`BphpDagResXor` refutation with `3 S` nodes. -/
def stdResXorEmbed : BphpDagResXor ell where
  size := 3 * P.size
  nodes := embedNodes P
  rule := embedRule P
  root := ⟨3 * P.root.val + 2, by have := P.root.isLt; omega⟩
  is_root := by
    change nodeAt P (3 * P.root.val + 2) = _
    rw [nodeAt_main]
    exact mainNode_root P

theorem stdResXor_embed_size : (stdResXorEmbed P).size = 3 * P.size := rfl

end

/-- Sanity check that `StdResXorRefutation` is inhabited: for `ℓ = 0` (2 pigeons, 1 hole) the
CNF clause `C_{0,1,h}` is already the empty clause. -/
example : StdResXorRefutation 0 where
  size := 1
  lines := fun _ => []
  rule := fun _ => .axiom_step 0 1 (bphp_pigeon_zero_ne_one 0) (fun b => b.elim0)
    (by simp [bphpCnfClause])
  root := 0
  is_root := rfl

/-! ### Part 4: the lower bound for standard `Res(⊕)` -/

/-- **Superpolynomial lower bound for standard DAG-like `Res(⊕)`** on the `BPHP` CNF:
for every `C`, for all large `ℓ`, every refutation of `BPHP(2^ℓ + 1 → 2^ℓ)` has at least
`n^C = (2^ℓ)^C` lines. -/
theorem bphp_std_res_xor_superpoly (C : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell → ∀ P : StdResXorRefutation ell,
      (2 ^ ell) ^ C ≤ P.size := by
  obtain ⟨ell₀, h⟩ := bphp_general_dag_res_xor_superpoly (C + 1)
  refine ⟨max ell₀ 2, fun ell hell P => ?_⟩
  have hQ := h ell (le_of_max_le_left hell) (stdResXorEmbed P)
  rw [stdResXor_embed_size] at hQ
  have h4 : 4 ≤ 2 ^ ell := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (le_of_max_le_right hell)
  rw [pow_succ] at hQ
  have : (2 ^ ell) ^ C * 4 ≤ 3 * P.size :=
    le_trans (Nat.mul_le_mul_left _ h4) hQ
  omega

end DagResXorSuperpoly
