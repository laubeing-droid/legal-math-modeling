import JurisLean.Experimental.HPRA.PolarizedSemiring
import JurisLean.Experimental.HPRA.KRelationCoupling
import JurisLean.Experimental.HPRA.RationalHybridFlow

/-!
# HPRA Experimental Pilot Aggregator & Kernel Axiom Audit (`HPRA-T01`–`HPRA-T03`)

Isolated experimental entry point (`JurisLean.Experimental.HPRA.All`).
Not imported by `JurisLean.lean`, `UnifiedOntology2026/*`, or `AxiomAudit.lean`.
Prints kernel axioms for every public theorem across `HPRA-T01`–`HPRA-T03`
during GitHub Actions `changed-module` CI verification.
-/

-- HPRA-T01: PolarizedSemiring
#print axioms JurisLean.Experimental.HPRA.poly_add_comm
#print axioms JurisLean.Experimental.HPRA.poly_add_assoc
#print axioms JurisLean.Experimental.HPRA.poly_add_idem
#print axioms JurisLean.Experimental.HPRA.poly_add_zero
#print axioms JurisLean.Experimental.HPRA.poly_zero_add
#print axioms JurisLean.Experimental.HPRA.poly_zero_mul
#print axioms JurisLean.Experimental.HPRA.poly_mul_zero
#print axioms JurisLean.Experimental.HPRA.poly_one_mul
#print axioms JurisLean.Experimental.HPRA.poly_mul_one
#print axioms JurisLean.Experimental.HPRA.poly_mul_comm
#print axioms JurisLean.Experimental.HPRA.poly_mul_assoc
#print axioms JurisLean.Experimental.HPRA.poly_left_distrib
#print axioms JurisLean.Experimental.HPRA.poly_right_distrib
#print axioms JurisLean.Experimental.HPRA.poly_no_cancellation
#print axioms JurisLean.Experimental.HPRA.poly_mul_nonempty
#print axioms JurisLean.Experimental.HPRA.evalBool_add
#print axioms JurisLean.Experimental.HPRA.evalBool_mul
#print axioms JurisLean.Experimental.HPRA.oldJoinPos_violates_zero_absorption
#print axioms JurisLean.Experimental.HPRA.ev_unionK_blank_left
#print axioms JurisLean.Experimental.HPRA.ev_unionK_comm
#print axioms JurisLean.Experimental.HPRA.toInfo4_unionK
#print axioms JurisLean.Experimental.HPRA.six_epistemic_states_distinct
#print axioms JurisLean.Experimental.HPRA.filterOut_multi_basis_survival

-- HPRA-T02: KRelationCoupling
#print axioms JurisLean.Experimental.HPRA.lookup_append
#print axioms JurisLean.Experimental.HPRA.sparseJoin_eq_totalJoin
#print axioms JurisLean.Experimental.HPRA.evalBool_sparseJoin
#print axioms JurisLean.Experimental.HPRA.p3_64combo_exact_match
#print axioms JurisLean.Experimental.HPRA.p3_indep_agg_false_positive_witness
#print axioms JurisLean.Experimental.HPRA.same_site_3way_coupling_distinguished
#print axioms JurisLean.Experimental.HPRA.case1_pay_when_paid_zero_absorption_and_trigger
#print axioms JurisLean.Experimental.HPRA.case2_third_party_deposit_witness
#print axioms JurisLean.Experimental.HPRA.stratified_defeat_matches_v16

-- HPRA-T03: RationalHybridFlow
#print axioms JurisLean.Experimental.HPRA.ratAdd_le_add_left
#print axioms JurisLean.Experimental.HPRA.ratMul_le_mul_right
#print axioms JurisLean.Experimental.HPRA.ratMul_le_mul_left
#print axioms JurisLean.Experimental.HPRA.rectFlow_tube_valid
#print axioms JurisLean.Experimental.HPRA.rectFlow_monotone_in_time
#print axioms JurisLean.Experimental.HPRA.rat_linear_semigroup
#print axioms JurisLean.Experimental.HPRA.deadline_continuous_guard_and_od08_alarm
#print axioms JurisLean.Experimental.HPRA.case2_dual_clock_and_defect_gapfill
#print axioms JurisLean.Experimental.HPRA.lpr_4x_cap_tube_monotonicity
#print axioms JurisLean.Experimental.HPRA.od07_cent_conservation_100_over_3
