/-
Copyright (c) 2026 Mert Kurhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mert Kurhan
-/
import DagResXorSuperpoly

/-!
# Axiom Audit

Prints the exact kernel axioms used by every main theorem in `DagResXorSuperpoly`.
All theorems must depend strictly on Lean's standard axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms DagResXorSuperpoly.dimInterVC_supermodular
#print axioms DagResXorSuperpoly.hallClosure_mono
#print axioms DagResXorSuperpoly.bphp_general_dag_res_xor_quadratic_lb
#print axioms DagResXorSuperpoly.point_promotion_lower_bound
#print axioms DagResXorSuperpoly.exists_subspace_lifted_seed
#print axioms DagResXorSuperpoly.subspace_promotion_lower_bound
#print axioms DagResXorSuperpoly.bphp_truncation_forces_prom_univ
#print axioms DagResXorSuperpoly.bphp_general_dag_res_xor_binom_lb
#print axioms DagResXorSuperpoly.bphp_general_dag_res_xor_superpoly_explicit
#print axioms DagResXorSuperpoly.bphp_general_dag_res_xor_superpoly
#print axioms DagResXorSuperpoly.BphpCnfDagResXor.toBundled
#print axioms DagResXorSuperpoly.bphp_cnf_dag_res_xor_quadratic_lb
#print axioms DagResXorSuperpoly.bphp_cnf_dag_res_xor_binom_lb
#print axioms DagResXorSuperpoly.bphp_cnf_dag_res_xor_superpoly_explicit
#print axioms DagResXorSuperpoly.bphp_cnf_dag_res_xor_superpoly
#print axioms DagResXorSuperpoly.stdResXorEmbed
#print axioms DagResXorSuperpoly.bphp_std_res_xor_superpoly
#print axioms DagResXorSuperpoly.Weak.bphp_general_dag_res_xor_binom_lb
#print axioms DagResXorSuperpoly.Weak.bphp_general_dag_res_xor_superpoly
#print axioms DagResXorSuperpoly.Weak.stdResXorEmbed
#print axioms DagResXorSuperpoly.Weak.bphp_std_res_xor_superpoly
