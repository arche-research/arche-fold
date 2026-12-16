/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/

import Arche.ArcFRS.KoalaBear12
import Arche.Obstructions.Weil6

/-!
# Arche.AxiomAudit — Transitive Axiom Verification

Audits every flagship theorem in `Arche.ArcFRS.KoalaBear12` and
`Arche.Obstructions.Weil6`, verifying that all proofs depend strictly on the
standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no custom axioms and no compiler-trusted evaluation.
-/

#print axioms Arche.ArcFRS.KoalaBear12.koalaBear_two_pow_21_dvd_sub_one
#print axioms Arche.ArcFRS.KoalaBear12.koalaBear_two_pow_24_dvd_sub_one
#print axioms Arche.ArcFRS.KoalaBear12.koalaArcOmega_isPrimitiveRoot
#print axioms Arche.ArcFRS.KoalaBear12.koalaArcOmega_pow_injective_on_message
#print axioms Arche.ArcFRS.KoalaBear12.contiguous_arc_noncollision_and_ratio
#print axioms Arche.ArcFRS.KoalaBear12.coset_folding_diagonal_collision
#print axioms Arche.ArcFRS.KoalaBear12.homSubmodule_finrank_and_pivots_le
#print axioms Arche.ArcFRS.KoalaBear12.folded_rs_interp_subspace_dim_le
#print axioms Arche.ArcFRS.KoalaBear12.koala_ext6_subquadratic_death_zone
#print axioms Arche.ArcFRS.KoalaBear12.koala_ext12_budget_escape
#print axioms Arche.ArcFRS.KoalaBear12.koala_ext12_proper_subfields_submerged
#print axioms Arche.ArcFRS.KoalaBear12.tier1_m64_kernel_certification
#print axioms Arche.ArcFRS.KoalaBear12.tier2_m128_and_100plus_kernel_certification

#print axioms Arche.Obstructions.Weil6.weilSixBlockHankel
#print axioms Arche.Obstructions.Weil6.weilSixBlockHankel_totalDegree_le_one
#print axioms Arche.Obstructions.Weil6.weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark
#print axioms Arche.Obstructions.Weil6.koala_weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark
#print axioms Arche.Obstructions.Weil6.fp2Subspace_frobenius_sq_fixed
#print axioms Arche.Obstructions.Weil6.fp3Subspace_frobenius_cube_fixed
#print axioms Arche.Obstructions.Weil6.weilSixBlock_subfield_rank_reduction
