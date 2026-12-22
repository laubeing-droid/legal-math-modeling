import JurisLean.RemainingClosure.Audit
import JurisLean.Review20261110.Audit
import JurisLean.FiniteMonotoneIteration
import JurisLean.DungFixedPoint
import JurisLean.HornFixedPoint
import JurisLean.WeightedSupNorm
import JurisLean.ULMAxiomAudit
import JurisLean.Genealogy.All
import JurisLean.KernelV3
import JurisLean.Hohfeld
import JurisLean.BanachCertificate

import JurisLean.BusinessRoot.Analytics
import JurisLean.FullMath.Probability.BetaInterval
import JurisLean.FullMath.Probability.Brier
import JurisLean.FullMath.Probability.Conditioning
import JurisLean.FullMath.Probability.DirichletPosterior
import JurisLean.FullMath.Probability.E01Contract
import JurisLean.FullMath.Probability.EvidenceIdentity
import JurisLean.FullMath.Probability.FiniteBN
import JurisLean.FullMath.Probability.Misspecification
import JurisLean.FullMath.Probability.ModelAveraging
import JurisLean.FullMath.Probability.PAV
import JurisLean.FullMath.Probability.SplitNoLeak
import JurisLean.FullMath.Probability.UnprocessedMass
import JurisLean.FullMath.Probability.VariableElimination

import JurisLean.Mandate.CohortInterval
import JurisLean.Mandate.CohortRate
import JurisLean.Mandate.DerivedCertificate
import JurisLean.Mandate.Disclosure
import JurisLean.Mandate.GameTree
import JurisLean.Mandate.GateTable
import JurisLean.Mandate.Kernel
import JurisLean.Mandate.LinearScorer
import JurisLean.Mandate.MatrixGame
import JurisLean.Mandate.RouteDecision
import JurisLean.Mandate.SourceRank
import JurisLean.Mandate.StructureInvariants
import JurisLean.Mandate.SubstrAdmission
import JurisLean.Mandate.TaxSlices
import JurisLean.Mandate.Waterfall

import JurisLean.Mandate.CaseIsomorphism
import JurisLean.Mandate.ReLUApprox
import JurisLean.Mandate.MixedPennies
import JurisLean.Mandate.ZeroSumSion
import JurisLean.Mandate.SequentialGames

import JurisLean.Mandate.OneShotDeviation
import JurisLean.Mandate.PureNash
import JurisLean.Mandate.ZeroSumValue

import JurisLean.External.FixedPointTheorems.apply_cubical_sperner
import JurisLean.External.FixedPointTheorems.brouwer
import JurisLean.External.FixedPointTheorems.convex_homeos
import JurisLean.External.FixedPointTheorems.cubical_sperner
import JurisLean.External.FixedPointTheorems.cubical_sperner_prep
import JurisLean.External.FixedPointTheorems.kakutani
import JurisLean.External.GameTheory.Concepts.ConstantSum
import JurisLean.External.GameTheory.Concepts.Deviation
import JurisLean.External.GameTheory.Concepts.Minimax
import JurisLean.External.GameTheory.Concepts.MixedExtension
import JurisLean.External.GameTheory.Concepts.ProductSimplexBrouwer
import JurisLean.External.GameTheory.Concepts.SecurityStrategy
import JurisLean.External.GameTheory.Concepts.SolutionConcepts
import JurisLean.External.GameTheory.Concepts.ZeroSum
import JurisLean.External.GameTheory.Concepts.ZeroSumNash
import JurisLean.External.GameTheory.Core.GameForm
import JurisLean.External.GameTheory.Core.GameProperties
import JurisLean.External.GameTheory.Core.KernelGame
import JurisLean.External.GameTheory.Languages.EFG.Refinements
import JurisLean.External.GameTheory.Languages.EFG.Syntax
import JurisLean.External.GameTheory.Math.Coupling
import JurisLean.External.GameTheory.Math.OptimizationLocalGlobal
import JurisLean.External.GameTheory.Math.PMFProduct
import JurisLean.External.GameTheory.Math.ParameterizedChain
import JurisLean.External.GameTheory.Math.Probability
import JurisLean.External.GameTheory.Math.ProbabilityMassFunction
import JurisLean.External.GameTheory.Math.TraceRun
import JurisLean.External.GameTheory.Semantics.DSMachine
import JurisLean.External.GameTheory.Semantics.TransitionTrace
import JurisLean.External.GameTheory.Theorems.Kuhn
import JurisLean.External.GameTheory.Theorems.Kuhn.BehavioralToMixed
import JurisLean.External.GameTheory.Theorems.Kuhn.BehavioralToMixedCore
import JurisLean.External.GameTheory.Theorems.Kuhn.CorrelatedRealization
import JurisLean.External.GameTheory.Theorems.Kuhn.KuhnModel
import JurisLean.External.GameTheory.Theorems.Kuhn.MixedToBehavioralCore
import JurisLean.External.GameTheory.Theorems.Kuhn.ObsModel
import JurisLean.External.GameTheory.Theorems.Minimax
import JurisLean.External.GameTheory.Theorems.NashExistenceMixed
import JurisLean.External.GameTheory.Theorems.OneShotDeviation

import JurisLean.External.NeuralNetworkProofs.ForMathlib.ConvolutionDegreeBound
import JurisLean.External.NeuralNetworkProofs.ForMathlib.ConvolutionIteratedDeriv
import JurisLean.External.NeuralNetworkProofs.ForMathlib.ConvolutionPolynomial
import JurisLean.External.NeuralNetworkProofs.ForMathlib.IteratedDerivPolynomial
import JurisLean.External.NeuralNetworkProofs.ForMathlib.PolynomialDistribution
import JurisLean.External.NeuralNetworkProofs.ForMathlib.RidgePowersSpan
import JurisLean.External.NeuralNetworkProofs.ForMathlib.SmoothCompactAntideriv
import JurisLean.External.NeuralNetworkProofs.ForMathlib.UniformRiemannConvolution
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.ClassM
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.Converse
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.Family
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.Mollify
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.MollifyDef
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.Ridge
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.SmoothEngine
import JurisLean.External.NeuralNetworkProofs.UniversalApproximation.Leshno.Theorem

import JurisLean.Mandate.ReLUFamily

-- Boundary-carrier modules whose theorems the six-boundary binding table names but that
-- no audit file used to read (CI uploaded them without printing their axioms).
import JurisLean.ReceiptAuthority
import JurisLean.AuthorityLattice
import JurisLean.TaintNoninterference
import JurisLean.Seams.ClaimBasis
import JurisLean.UnifiedOntology2026.All

import JurisLean.Seams.AdjudicationBridge
import JurisLean.Seams.BoundaryClosure
import JurisLean.Seams.InstitutionalEffects
import JurisLean.Seams.PayoffEquilibrium
import JurisLean.Seams.PrecedentFlow
import JurisLean.Seams.Representation
import JurisLean.Seams.SourceNorms
import JurisLean.Seams.Temporal
import JurisLean.Seams.Uncertainty

import JurisLean.Seams.Probability
import JurisLean.Seams.Unified

import JurisLean.Seams.FullProcess

import JurisLean.Seams.BoundaryBridge5

import JurisLean.Seams.BurdenStatutes
import JurisLean.Seams.LegacyConeBridge
import JurisLean.Seams.ReductionConditions2
import JurisLean.Seams.Transitions
import JurisLean.Seams.UnifiedInstance

import JurisLean.Seams.SanctionInterest
import JurisLean.Seams.StatuteChain

import JurisLean.Seams.CaseInput

import JurisLean.Seams.Limitation

import JurisLean.Seams.UnifiedSemantics

import JurisLean.Seams.UnifiedArgumentation

import JurisLean.Seams.UnifiedAdmission

import JurisLean.Seams.UnifiedFinalization

import JurisLean.Seams.UnifiedQuantities

import JurisLean.Seams.UnifiedBeta

import JurisLean.Seams.UnifiedUtility

import JurisLean.Seams.UnifiedEvents

import JurisLean.Seams.UnifiedComposition

import JurisLean.Seams.UnifiedNormFlow

import JurisLean.Seams.UnifiedPerformance

import JurisLean.Seams.UnifiedAnalysis

import JurisLean.Seams.UnifiedLegacy

import JurisLean.Seams.UnifiedCAD

import JurisLean.Seams.UnifiedGuards

import JurisLean.Seams.UnifiedSummary

import JurisLean.Seams.UnifiedCAD2
import JurisLean.Seams.UnifiedHornIT

import JurisLean.Seams.UnifiedBetaDomain
import JurisLean.Seams.UnifiedCADCore
import JurisLean.Seams.UnifiedFourteenFamilies
import JurisLean.Seams.UnifiedTrajectory

import JurisLean.Seams.UnifiedNeedlesS0S1
import JurisLean.Seams.UnifiedNeedlesS2
import JurisLean.Seams.UnifiedNeedlesS3a
import JurisLean.Seams.UnifiedNeedlesS3b
import JurisLean.Seams.UnifiedNeedlesS4
import JurisLean.Seams.UnifiedNeedlesS5
import JurisLean.Seams.UnifiedNeedlesS6S7
import JurisLean.Seams.UnifiedNeedlesTotal
import JurisLean.Seams.UnifiedNeedlesXT
import JurisLean.Seams.UnifiedNeedlesXU

import JurisLean.Seams.UnifiedQuantileNarrow
import JurisLean.Seams.UnifiedNeedlesGap05
import JurisLean.Seams.UnifiedNeedlesGapMid
import JurisLean.Seams.UnifiedNeedlesGapLate
import JurisLean.Seams.UnifiedW4Interp
import JurisLean.Seams.UnifiedW4Games
import JurisLean.Seams.UnifiedW4Behavior
import JurisLean.Seams.UnifiedW4Deviation

import JurisLean.Seams.UnifiedEvalLayer

import JurisLean.Seams.UnifiedPayoffChain
import JurisLean.Seams.UniformContinuous

import JurisLean.Seams.UnifiedNetTrajectory

import JurisLean.Seams.UnifiedEquilExist

import JurisLean.Seams.UnifiedCalendar
import JurisLean.Seams.UnifiedQuantLedger

import JurisLean.Seams.UnifiedMasterNeedle

import JurisLean.Candidates.CausalSelection20261027
import JurisLean.Candidates.U11_1NamedCausalBridge20261030
import JurisLean.Candidates.U11_1OriginalInstances20261030
import JurisLean.Candidates.U12_1CausalPolicyBridge20261030
import JurisLean.Candidates.U12_1OriginalInstances20261030
import JurisLean.Candidates.U10_1RefreshRuleProtocol20261030
import JurisLean.Candidates.U02_4ExternalConditionRisk20261030
import JurisLean.Candidates.Final20261021.Decision
import JurisLean.Candidates.U06_1FiniteBellman20261030
import JurisLean.Candidates.U06_2EquilibriumTransfer20261030
import JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030
import JurisLean.Candidates.U12_3MARSequential20261030
import JurisLean.Candidates.U12_3SequentialFinite20261030
import JurisLean.Candidates.U13_4ColdStartFallback20261030
import JurisLean.Candidates.U01_4OriginalClosureAudit20261030
import JurisLean.Candidates.U04_4OriginalClosureAudit20261031
import JurisLean.Candidates.U05_1OriginalClosureAudit20261031
import JurisLean.Candidates.U05_3OriginalSelectiveRiskAudit20261101
import JurisLean.Candidates.U05_5OriginalShiftAudit20261101
import JurisLean.Candidates.U05_6OriginalMonitoringAudit20261101
import JurisLean.Candidates.U06_1OriginalCashIdentityAudit20261101
import JurisLean.Candidates.U06_2OriginalExpectedUtilityAudit20261101
import JurisLean.Candidates.U06_3OriginalStrategyAudit20261102
import JurisLean.Candidates.U06_6OriginalRiskEvaluationAudit20261102
import JurisLean.Candidates.U06_7OriginalChapterAudit20261102
import JurisLean.Candidates.Original07_3RowInterpretationAudit20261102
import JurisLean.Candidates.Original07_4ObservationInstanceAudit20261102
import JurisLean.Candidates.HarnessOriginalInstancesAudit20261031
import JurisLean.Candidates.U06_4ConditionalInformationAudit20261031
import JurisLean.Candidates.U06_5OriginalClosureAudit20261031
import JurisLean.Candidates.BetaFutureSampling20261031
import JurisLean.Candidates.BernoulliMeanInstance20261031
import JurisLean.Candidates.BetaEnclosureInstance20261031
import JurisLean.Candidates.U00SourcePersonalEpisodeAudit20261031
import JurisLean.Candidates.CompilerOriginalBoundariesAudit20261031
import JurisLean.Candidates.U06_5FiniteObservationInstanceAudit20261031

import JurisLean.RemainingClosure.CNSemanticConnection
import JurisLean.RemainingClosure.CouplingLift
import JurisLean.RemainingClosure.EntitySemantics
import JurisLean.RemainingClosure.EvidenceConditioning
import JurisLean.RemainingClosure.FullEventLog
import JurisLean.RemainingClosure.InterpretationChoice
import JurisLean.RemainingClosure.MultiAgentFeedback
import JurisLean.RemainingClosure.PolicyIndependentFeedback
import JurisLean.RemainingClosure.ProcessTransport
import JurisLean.RemainingClosure.RuleEvolution
import JurisLean.RemainingClosure.TemporalFeedback
import JurisLean.RemainingClosure.UnifiedClosure
import JurisLean.RemainingClosure.W1Atoms
import JurisLean.RemainingClosure.W1Audit
import JurisLean.RemainingClosure.W1Invariant
import JurisLean.RemainingClosure.W1Laws
import JurisLean.RemainingClosure.W1Sharp
import JurisLean.RemainingClosure.W1Transport

import JurisLean.Candidates.FormalTail20261024

import JurisLean.UnifiedOntology2026.AxiomsIndependence
import JurisLean.UnifiedOntology2026.CoreCounterexamples
import JurisLean.UnifiedOntology2026.InputDerived
import JurisLean.UnifiedOntology2026.OperatorsOp1ToOp4
import JurisLean.UnifiedOntology2026.OperatorsOp5ToOp8

import JurisLean.UnifiedOntology2026.V16ProbabilisticAndCost
import JurisLean.UnifiedOntology2026.V16UnifiedKernel

#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskPolicies_mem_iff
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskPolicies_common_member_is_feasible
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskPolicies_mem_each_expected_loss_le
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskPickMaxMin_some_spec
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskPickMaxMin_none_iff_empty
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemoCommonPolicies_eq_univ
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_expected_utility_values
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_expected_loss_values
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_loss_nonnegative
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_unconstrained_original_optimum
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_filter_at_two_is_singleton
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_risk_picker_selects_one
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_filter_at_zero_is_empty
#print axioms JurisLean.Candidates.U06_6OriginalRiskEvaluation20261102.riskDemo_zero_limit_picker_returns_none
#print axioms JurisLean.Candidates.U06_7OriginalCashBargainBridge20261102.terminal_cash_event_ids_nodup
#print axioms JurisLean.Candidates.U06_7OriginalCashBargainBridge20261102.terminal_cash_net_is_gross
#print axioms JurisLean.Candidates.U06_7OriginalCashBargainBridge20261102.terminal_cash_utility_matches_w4
#print axioms JurisLean.Candidates.Original07_3RowInterpretation20261102.interpretation_rowSeam
#print axioms JurisLean.Candidates.Original07_3RowInterpretation20261102.same_raw_event_distinct_row_seams
#print axioms JurisLean.Candidates.Original07_4ObservationInstance20261102.unit_bool_retraction_not_reflection

/-! Axiom audit for formal core release v1. -/

open FiniteMonotoneSystem
#print axioms exists_fixpoint_le_card
#print axioms fixed_at_card

open DungAAF
#print axioms grounded_is_least_fixed_point

open HornSystem
#print axioms horn_completeness
#print axioms horn_result_unique_least_fixed_point

#print axioms weightedSupDist_separates_points

#print axioms JurisLean.KernelV3.mkEval_judgment
#print axioms JurisLean.KernelV3.mkEval_disposition
#print axioms JurisLean.KernelV3.judgment_notEstablished_does_not_force_truth_false
#print axioms JurisLean.KernelV3.transfer_confirmatory_identity
#print axioms JurisLean.KernelV3.transfer_performance_identity
#print axioms JurisLean.KernelV3.transfer_proceduralBinding_identity
#print axioms JurisLean.KernelV3.transfer_constitutive_updates_R
#print axioms JurisLean.KernelV3.transfer_constitutive_preserves_K
#print axioms JurisLean.KernelV3.narrowCandidates_preserves_R
#print axioms JurisLean.KernelV3.narrowCandidates_is_subset
#print axioms JurisLean.KernelV3.evalBatch_only_returns_asked_questions
#print axioms JurisLean.KernelV3.procedural_judgment_does_not_auto_create_substantive
#print axioms JurisLean.KernelV3.applicableNorm_t_not_independent
#print axioms JurisLean.KernelV3.applicableNorm_fails_closed_when_t_precedes_fact

#print axioms JurisLean.Hohfeld.opposite_involutive
#print axioms JurisLean.Hohfeld.correlative_involutive
#print axioms JurisLean.Hohfeld.opposite_ne_self
#print axioms JurisLean.Hohfeld.correlative_ne_self

#print axioms JurisLean.BanachCertificateV3.no_certificate_rejected
#print axioms JurisLean.BanachCertificateV3.certificate_has_q_lt_one_scaled
#print axioms JurisLean.BanachCertificateV3.certificate_error_within_tolerance
#print axioms JurisLean.BanachCertificateV3.certificate_has_nonempty_domain
#print axioms JurisLean.BanachCertificateV3.certificate_has_positive_iterations

/-! Genealogy theorem-level campaign (142 theorems). -/
#print axioms JurisLean.Genealogy.Part0.P002.same_pair_same_concept
#print axioms JurisLean.Genealogy.Part0.P002.different_pair_different_concept
#print axioms JurisLean.Genealogy.Part0.P003.translation_preserves_definition_id
#print axioms JurisLean.Genealogy.Part0.P003.canonical_slot_is_single_valued
#print axioms JurisLean.Genealogy.Part0.P009.strictly_increasing_version_enters
#print axioms JurisLean.Genealogy.Part0.P009.nonincreasing_version_is_outside
#print axioms JurisLean.Genealogy.Part0.P010.anonymization_exits_personal_set
#print axioms JurisLean.Genealogy.Part0.P010.sensitive_triple_consent_positive
#print axioms JurisLean.Genealogy.Part0.P036.obligational_signature_mismatch
#print axioms JurisLean.Genealogy.Part0.P036.real_signature_mismatch
#print axioms JurisLean.Genealogy.Part0.P012.interruption_restarts
#print axioms JurisLean.Genealogy.Part0.P012.second_commencement_is_identity
#print axioms JurisLean.Genealogy.Part1.P014.source_grade_total
#print axioms JurisLean.Genealogy.Part1.P015.lex_superior_left
#print axioms JurisLean.Genealogy.Part1.P015.old_special_vs_new_general_unknown
#print axioms JurisLean.Genealogy.Part1.P015.same_rank_day_nature_unknown
#print axioms JurisLean.Genealogy.Part1.P018.transition_requires_version_and_fact
#print axioms JurisLean.Genealogy.Part1.P018.transition_version_mismatch_holds
#print axioms JurisLean.Genealogy.Part1.P019.shall_refer_without_reason_follows
#print axioms JurisLean.Genealogy.Part1.P019.may_reference_nonbinding
#print axioms JurisLean.Genealogy.Part1.P020.specialized_rule_wins_first
#print axioms JurisLean.Genealogy.Part1.P020.no_applicable_rule_returns_none
#print axioms JurisLean.Genealogy.Part1.P021.renvoi_back_uses_forum_and_terminates
#print axioms JurisLean.Genealogy.Part1.P022.named_rule_removed
#print axioms JurisLean.Genealogy.Part1.P022.other_rule_preserved
#print axioms JurisLean.Genealogy.Part1.P023.missing_version_unknown
#print axioms JurisLean.Genealogy.Part1.P023.missing_jurisdiction_unknown
#print axioms JurisLean.Genealogy.Part1.P024.cause_route_head_hit
#print axioms JurisLean.Genealogy.Part1.P024.cause_route_empty_unknown
#print axioms JurisLean.Genealogy.Part2.P029.secondary_without_primary_violation_is_false
#print axioms JurisLean.Genealogy.Part2.P029.matching_secondary_attachment
#print axioms JurisLean.Genealogy.Part2.P034.claim_available_complete_iff
#print axioms JurisLean.Genealogy.Part2.P034.unregistered_basis_unknown
#print axioms JurisLean.Genealogy.Part2.P035.agency_attributes_principal
#print axioms JurisLean.Genealogy.Part2.P035.representation_outside_scope_none
#print axioms JurisLean.Genealogy.Part2.P035.impersonation_ratified_principal
#print axioms JurisLean.Genealogy.Part2.P038.competition_is_three_way_conjunction
#print axioms JurisLean.Genealogy.Part2.P038.all_three_true_establish
#print axioms JurisLean.Genealogy.Part3.P042.equal_factors_fixed
#print axioms JurisLean.Genealogy.Part3.P042.weakest_factor_witness
#print axioms JurisLean.Genealogy.Part3.P047.two_sided_but_for_true
#print axioms JurisLean.Genealogy.Part3.P047.one_side_missing_unknown
#print axioms JurisLean.Genealogy.Part3.P048.exemption_requires_own_elements
#print axioms JurisLean.Genealogy.Part3.P048.exemption_complete_witness
#print axioms JurisLean.Genealogy.Part3.P049.good_cause_extension_admits
#print axioms JurisLean.Genealogy.Part3.P049.late_without_good_cause_barred
#print axioms JurisLean.Genealogy.Part3.P050.any_listed_illegality_excludes
#print axioms JurisLean.Genealogy.Part3.P050.empty_exclusion_list_does_not_exclude
#print axioms JurisLean.Genealogy.Part3.P051.boundary_inputs_complete
#print axioms JurisLean.Genealogy.Part3.P051.boundary_records_input_only
#print axioms JurisLean.Genealogy.Part3.P052.mapping_complete_iff_all_required_traced
#print axioms JurisLean.Genealogy.Part3.P052.mapping_complete_witness
#print axioms JurisLean.Genealogy.Part3.P094.first_present_anchor_witness
#print axioms JurisLean.Genealogy.Part3.P094.empty_anchor_rules_unknown
#print axioms JurisLean.Genealogy.Part3.P095.commencement_cell_hit
#print axioms JurisLean.Genealogy.Part3.P095.empty_commencement_matrix_unknown
#print axioms JurisLean.Genealogy.Part4.P057.analogy_three_conditions
#print axioms JurisLean.Genealogy.Part4.P057.distinction_blocks_analogy
#print axioms JurisLean.Genealogy.Part4.P058.toulmin_six_slot_witness
#print axioms JurisLean.Genealogy.Part4.P060.isolated_branch_preserved
#print axioms JurisLean.Genealogy.Part4.P061.pinned_reading_immune_to_low_attack
#print axioms JurisLean.Genealogy.Part4.P062.two_senses_without_context_ambiguous
#print axioms JurisLean.Genealogy.Part4.P062.context_resolves
#print axioms JurisLean.Genealogy.Part4.P063.rule_all_or_nothing_true
#print axioms JurisLean.Genealogy.Part4.P063.principle_positive_weight_is_weight_only
#print axioms JurisLean.Genealogy.Part4.P064.preorder_with_legal_incomparability
#print axioms JurisLean.Genealogy.Part4.P065.lawmaking_requires_three_true
#print axioms JurisLean.Genealogy.Part4.P065.missing_gap_signal_blocks
#print axioms JurisLean.Genealogy.Part4.P066.gap_detection_preserves_signal_roster
#print axioms JurisLean.Genealogy.Part4.P066.gap_signal_detected
#print axioms JurisLean.Genealogy.Part4.P068.several_without_share_invalid
#print axioms JurisLean.Genealogy.Part4.P068.several_with_share_valid
#print axioms JurisLean.Genealogy.Part4.P070.unknown_damage_none
#print axioms JurisLean.Genealogy.Part4.P070.registered_damage_witness
#print axioms JurisLean.Genealogy.Part4.P073.declaration_floor_is_max
#print axioms JurisLean.Genealogy.Part4.P073.declaration_band_order_witness
#print axioms JurisLean.Genealogy.Part4.P074.prohibited_is_illegal
#print axioms JurisLean.Genealogy.Part4.P074.unknown_unlawfulness_is_violation
#print axioms JurisLean.Genealogy.Part4.P078.mediation_overlap_witness
#print axioms JurisLean.Genealogy.Part4.P078.mediation_disjoint_witness
#print axioms JurisLean.Genealogy.Part4.P079.settlement_ev_accept_witness
#print axioms JurisLean.Genealogy.Part4.P079.settlement_ev_reject_witness
#print axioms JurisLean.Genealogy.Part4.P080.plea_fixed_prefix_advances
#print axioms JurisLean.Genealogy.Part4.P080.plea_skip_fails_closed
#print axioms JurisLean.Genealogy.Part4.P081.fraud_voids_tactic
#print axioms JurisLean.Genealogy.Part4.P082.preservation_without_ground_infeasible
#print axioms JurisLean.Genealogy.Part4.P084.appeal_ev_positive_witness
#print axioms JurisLean.Genealogy.Part4.P084.appeal_ev_negative_witness
#print axioms JurisLean.Genealogy.Part4.P085.undisclosed_fee_none
#print axioms JurisLean.Genealogy.Part4.P086.contingency_fee_cap_witness
#print axioms JurisLean.Genealogy.Part4.P086.contingency_fee_below_cap_witness
#print axioms JurisLean.Genealogy.Part4.P087.should_follow_iff_reason_absent
#print axioms JurisLean.Genealogy.Part4.P089.retrieval_two_true_compliant
#print axioms JurisLean.Genealogy.Part4.P089.retrieval_missing_report_noncompliant
#print axioms JurisLean.Genealogy.Part5.P096.two_segment_refinement
#print axioms JurisLean.Genealogy.Part5.P096.empty_segments_zero
#print axioms JurisLean.Genealogy.Part5.P097.allocate_one_underfunded
#print axioms JurisLean.Genealogy.Part5.P097.allocate_one_overfunded
#print axioms JurisLean.Genealogy.Part5.P097.two_debt_conservation_witness
#print axioms JurisLean.Genealogy.Part5.P098.clamp_below_to_low
#print axioms JurisLean.Genealogy.Part5.P098.clamp_below_in_band
#print axioms JurisLean.Genealogy.Part5.P098.clamp_above_to_high
#print axioms JurisLean.Genealogy.Part5.P098.clamp_above_in_band
#print axioms JurisLean.Genealogy.Part5.P098.clamp_inside_fixed
#print axioms JurisLean.Genealogy.Part5.P098.clamp_inside_idempotent
#print axioms JurisLean.Genealogy.Part5.P099.progressive_three_bracket_witness
#print axioms JurisLean.Genealogy.Part5.P099.progressive_two_effective_brackets_witness
#print axioms JurisLean.Genealogy.Part5.P100.unknown_damage_formula_none
#print axioms JurisLean.Genealogy.Part5.P100.registered_damage_formula_witness
#print axioms JurisLean.Genealogy.Part5.P102.delay_interest_formula
#print axioms JurisLean.Genealogy.Part5.P103.no_consent_no_transition
#print axioms JurisLean.Genealogy.Part5.P103.consent_and_legal_edge_moves
#print axioms JurisLean.Genealogy.Part5.P103.consent_cannot_create_nonedge
#print axioms JurisLean.Genealogy.Part5.P114.deduction_bridges
#print axioms JurisLean.Genealogy.Part5.P114.probability_one_not_deduction
#print axioms JurisLean.Genealogy.Part5.P117.structural_equivalence_assertion_invalid
#print axioms JurisLean.Genealogy.Part5.P117.similarity_stays_candidate
#print axioms JurisLean.Genealogy.Part6.P105.disposition_valid_path
#print axioms JurisLean.Genealogy.Part6.P105.disposition_invalid_jump
#print axioms JurisLean.Genealogy.Part6.P106.swapped_parties_same_subject
#print axioms JurisLean.Genealogy.Part6.P106.different_cause_not_same_subject
#print axioms JurisLean.Genealogy.Part6.P107.legal_fact_script_rejected
#print axioms JurisLean.Genealogy.Part6.P121.failed_gate_keeps_candidate
#print axioms JurisLean.Genealogy.Part6.P121.passed_gate_sets_admitted
#print axioms JurisLean.Genealogy.Part6.P122.version_triplet_binding_identity
#print axioms JurisLean.Genealogy.Part6.P124.disclosed_is_compliant
#print axioms JurisLean.Genealogy.Part6.P124.undisclosed_is_noncompliant
#print axioms JurisLean.Genealogy.Part6.P125.detected_pattern_blocks
#print axioms JurisLean.Genealogy.Part6.P126.foreign_unadapted_blocked
#print axioms JurisLean.Genealogy.Part6.P126.home_jurisdiction_not_blocked
#print axioms JurisLean.Genealogy.Part6.P127.verbatim_prefix_hit_witness
#print axioms JurisLean.Genealogy.Part6.P127.verbatim_prefix_miss_witness
#print axioms JurisLean.Genealogy.Part6.P128.all_due_process_elements_present
#print axioms JurisLean.Genealogy.Part6.P128.missing_reason_record_fails
#print axioms JurisLean.Genealogy.Part6.P129.anonymization_boundary_two_conditions
#print axioms JurisLean.Genealogy.Part6.P130.lifecycle_listed_edge_valid
#print axioms JurisLean.Genealogy.Part6.P130.lifecycle_unlisted_edge_invalid
#print axioms JurisLean.Genealogy.Part6.P131.replay_empty_log_idempotent
#print axioms JurisLean.Genealogy.Part6.P131.existing_command_replay_witness
#print axioms JurisLean.Genealogy.Part6.P132.listed_action_requires_its_gate

/-! Round 9: general upgrades + boundary theorems. -/
#print axioms JurisLean.Genealogy.General.P052_subsumeComplete_iff_all
#print axioms JurisLean.Genealogy.General.P042_min3Nat_le_all
#print axioms JurisLean.Genealogy.General.P042_grade_capped
#print axioms JurisLean.Genealogy.General.P073_le_maxNat_left
#print axioms JurisLean.Genealogy.General.P073_mergedDeclaration_low_le_high
#print axioms JurisLean.Genealogy.General.P084_mul_monotone_probability_strict
#print axioms JurisLean.Genealogy.General.P084_appealWorthwhile_of_mul_le
#print axioms JurisLean.Genealogy.General.P084_appealWorthwhile_monotone_strict
#print axioms JurisLean.Genealogy.General.P097_add_assoc_local
#print axioms JurisLean.Genealogy.General.P097_allocate_conservation
#print axioms JurisLean.Genealogy.General.P099_progressiveTax3_nonnegative
#print axioms JurisLean.Genealogy.General.P099_progressiveTax3_first_bracket
#print axioms JurisLean.Genealogy.General.P127_isPrefixChars_refl_list
#print axioms JurisLean.Genealogy.General.P127_isPrefixChars_refl
#print axioms JurisLean.Genealogy.General.P127_prepend_monotonicity_counterexample
#print axioms JurisLean.Genealogy.General.P127_isPrefixChars_append_right
#print axioms JurisLean.Genealogy.General.P131_effectLogApply_idempotent
#print axioms JurisLean.Genealogy.Boundary.partialValue_openObligations_nonempty
#print axioms JurisLean.Genealogy.Boundary.failure_map_identity
#print axioms JurisLean.Genealogy.Boundary.noExtensions_family_empty
#print axioms JurisLean.Genealogy.Boundary.incomplete_adjudication_is_solverIncomplete
#print axioms JurisLean.Genealogy.Boundary.adverseAuthority_requires_unmet

/-! T-spectrum batch 1. -/
#print axioms JurisLean.Genealogy.TSpectrum.T01.eval_substitution
#print axioms JurisLean.Genealogy.TSpectrum.T02.finite_ground_instances
#print axioms JurisLean.Genealogy.TSpectrum.T03.iter_subset_of_prefixed
#print axioms JurisLean.Genealogy.TSpectrum.T04.derived_iff_rule_model_entails
#print axioms JurisLean.Genealogy.TSpectrum.T05.undercut_defeat_independent_of_preference
#print axioms JurisLean.Genealogy.TSpectrum.T05.rebuttal_counterexample
#print axioms JurisLean.Genealogy.TSpectrum.T06.transition_origin
#print axioms JurisLean.Genealogy.TSpectrum.T07.eval_exactexpr_denotation
#print axioms JurisLean.Genealogy.TSpectrum.T08.division_total_iff_domain_empty
#print axioms JurisLean.Genealogy.TSpectrum.T09.rounding_without_basis_unknown
#print axioms JurisLean.Genealogy.TSpectrum.T10.select_version_unique_or_unknown
#print axioms JurisLean.Genealogy.TSpectrum.T11.one_hop_renvoi_terminates
#print axioms JurisLean.Genealogy.TSpectrum.T12.scoped_override_preserves_unaffected_rules
#print axioms JurisLean.Genealogy.TSpectrum.T13.parallel_projection
#print axioms JurisLean.Genealogy.TSpectrum.T14.strictest_is_join
#print axioms JurisLean.Genealogy.TSpectrum.T15.truth_vector_bisimulation
#print axioms JurisLean.Genealogy.TSpectrum.T16.check_af_sound
#print axioms JurisLean.Genealogy.TSpectrum.T17.anchor_selected_by_rule
#print axioms JurisLean.Genealogy.TSpectrum.T18.period_effect_bound_to_kind
#print axioms JurisLean.Genealogy.TSpectrum.T19.progressive_and_multiplier_correct
#print axioms JurisLean.Genealogy.TSpectrum.T20.route_and_exclusion_sound

/-! T-spectrum batch 2. -/
#print axioms JurisLean.Genealogy.TSpectrum.T21.interest_segment_refinement
#print axioms JurisLean.Genealogy.TSpectrum.T22.residual_payment_le
#print axioms JurisLean.Genealogy.TSpectrum.T22.payment_offset_conservation
#print axioms JurisLean.Genealogy.TSpectrum.T23.fixed_scheme_conservation
#print axioms JurisLean.Genealogy.TSpectrum.T24.asset_pool_no_duplicate_consumption
#print axioms JurisLean.Genealogy.TSpectrum.T25.priority_waterfall_monotone
#print axioms JurisLean.Genealogy.TSpectrum.T26.interruption_resume_preserves_checkpoint
#print axioms JurisLean.Genealogy.TSpectrum.T27.admitted_rule_has_four_witnesses
#print axioms JurisLean.Genealogy.TSpectrum.T28.compile_structure_preserving
#print axioms JurisLean.Genealogy.TSpectrum.T29.evaluate_multi_contract
#print axioms JurisLean.Genealogy.TSpectrum.T30.version_package_isolation
#print axioms JurisLean.Genealogy.TSpectrum.T31.record_override_audit
#print axioms JurisLean.Genealogy.TSpectrum.T32.runtime_reference_consistency
#print axioms JurisLean.Genealogy.TSpectrum.T33.external_output_does_not_relabel
#print axioms JurisLean.Genealogy.TSpectrum.T34.business_does_not_pollute_legal
#print axioms JurisLean.Genealogy.TSpectrum.T35.paper_claim_consistency
#print axioms JurisLean.Genealogy.TSpectrum.T36.completion_acceptance
#print axioms JurisLean.Genealogy.TSpectrum.T37.unified_probability_preserves_legal_identity
#print axioms JurisLean.Genealogy.TSpectrum.T38.conditioning_zero_mass_unknown
#print axioms JurisLean.Genealogy.TSpectrum.T38.conditioning_excludes_false_event
#print axioms JurisLean.Genealogy.TSpectrum.T39.variable_elimination_equals_independent_enumeration
#print axioms JurisLean.Genealogy.TSpectrum.T40.observational_identity
#print axioms JurisLean.Genealogy.TSpectrum.T40.hidden_change_preserves_observation

/-! T-spectrum batch 3. -/
#print axioms JurisLean.Genealogy.TSpectrum.T41.valid_split_requires_time_order
#print axioms JurisLean.Genealogy.TSpectrum.T42.fully_specified_witness
#print axioms JurisLean.Genealogy.TSpectrum.T43.observedSuccesses_le_total
#print axioms JurisLean.Genealogy.TSpectrum.T44.empirical_requires_justification
#print axioms JurisLean.Genealogy.TSpectrum.T45.calibration_recorded
#print axioms JurisLean.Genealogy.TSpectrum.T46.proper_posterior_witness
#print axioms JurisLean.Genealogy.TSpectrum.T47.legal_identity_preserved
#print axioms JurisLean.Genealogy.TSpectrum.T48.pav_single_fixed
#print axioms JurisLean.Genealogy.TSpectrum.T49.brier_perfect_prediction
#print axioms JurisLean.Genealogy.TSpectrum.T50.valid_interval_iff
#print axioms JurisLean.Genealogy.TSpectrum.T51.direction_explicit
#print axioms JurisLean.Genealogy.TSpectrum.T52.effectiveWeight_le_weight
#print axioms JurisLean.Genealogy.TSpectrum.T53.bound_witness
#print axioms JurisLean.Genealogy.TSpectrum.T54.logistic_deterministic
#print axioms JurisLean.Genealogy.TSpectrum.T55.stageOrder_trichotomy
#print axioms JurisLean.Genealogy.TSpectrum.T56.signature_deterministic
#print axioms JurisLean.Genealogy.TSpectrum.T57.directed_witness
#print axioms JurisLean.Genealogy.TSpectrum.T58.isCompleteDifference_iff
#print axioms JurisLean.Genealogy.TSpectrum.T59.horn_form_deterministic
#print axioms JurisLean.Genealogy.TSpectrum.T60.role_preservation

/-! T-spectrum batch 4 (T61-T127). -/
#print axioms JurisLean.Genealogy.TSpectrum.T61.T61_conflict_deterministic
#print axioms JurisLean.Genealogy.TSpectrum.T62.T62_mandatory_overrides
#print axioms JurisLean.Genealogy.TSpectrum.T63.T63_fail_closed
#print axioms JurisLean.Genealogy.TSpectrum.T64.T64_bias_explicit
#print axioms JurisLean.Genealogy.TSpectrum.T65.T65_version_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T66.T66_certificate_fields
#print axioms JurisLean.Genealogy.TSpectrum.T67.T67_vc_declared
#print axioms JurisLean.Genealogy.TSpectrum.T68.T68_certified_witness
#print axioms JurisLean.Genealogy.TSpectrum.T69.T69_chain_independent
#print axioms JurisLean.Genealogy.TSpectrum.T70.T70_llm_always_candidate
#print axioms JurisLean.Genealogy.TSpectrum.T71.T71_ig_recorded
#print axioms JurisLean.Genealogy.TSpectrum.T72.T72_completion_declared
#print axioms JurisLean.Genealogy.TSpectrum.T73.T73_lipschitz_bounded
#print axioms JurisLean.Genealogy.TSpectrum.T74.T74_stopping_explicit
#print axioms JurisLean.Genealogy.TSpectrum.T75.T75_trust_numeric
#print axioms JurisLean.Genealogy.TSpectrum.T76.T76_dtmc_finite
#print axioms JurisLean.Genealogy.TSpectrum.T77.T77_reach_finite
#print axioms JurisLean.Genealogy.TSpectrum.T78.T78_bellman_declared
#print axioms JurisLean.Genealogy.TSpectrum.T79.T79_mdp_finite
#print axioms JurisLean.Genealogy.TSpectrum.T80.T80_lp_explicit
#print axioms JurisLean.Genealogy.TSpectrum.T81.T81_nash_feasible
#print axioms JurisLean.Genealogy.TSpectrum.T82.T82_game_grounded
#print axioms JurisLean.Genealogy.TSpectrum.T83.T83_stochastic_declared
#print axioms JurisLean.Genealogy.TSpectrum.T84.T84_fit_dual
#print axioms JurisLean.Genealogy.TSpectrum.T85.T85_info_computed
#print axioms JurisLean.Genealogy.TSpectrum.T86.T86_disclosure_separate
#print axioms JurisLean.Genealogy.TSpectrum.T87.T87_spectral_finite
#print axioms JurisLean.Genealogy.TSpectrum.T88.T88_scm_witness
#print axioms JurisLean.Genealogy.TSpectrum.T89.T89_belief_distinguished
#print axioms JurisLean.Genealogy.TSpectrum.T90.T90_timing_declared
#print axioms JurisLean.Genealogy.TSpectrum.T91.T91_category_concrete
#print axioms JurisLean.Genealogy.TSpectrum.T92.T92_lifecycle_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T93.T93_recovery_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T94.T94_gate_explicit
#print axioms JurisLean.Genealogy.TSpectrum.T95.T95_structure_kept
#print axioms JurisLean.Genealogy.TSpectrum.T96.T96_trace_kept
#print axioms JurisLean.Genealogy.TSpectrum.T97.T97_template_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T98.T98_schedule_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T99.T99_graph_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T100.T100_chain_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T101.T101_business_computed
#print axioms JurisLean.Genealogy.TSpectrum.T102.T102_distillation_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T103.T103_anon_verified
#print axioms JurisLean.Genealogy.TSpectrum.T104.T104_projection_declared
#print axioms JurisLean.Genealogy.TSpectrum.T105.T105_bridge_refined
#print axioms JurisLean.Genealogy.TSpectrum.T106.T106_map_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T107.T107_coverage_declared
#print axioms JurisLean.Genealogy.TSpectrum.T108.T108_writeoff_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T109.T109_unified_declared
#print axioms JurisLean.Genealogy.TSpectrum.T110.T110_ceiling_set
#print axioms JurisLean.Genealogy.TSpectrum.T111.T111_acceptance_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T112.T112_dual_track_separated
#print axioms JurisLean.Genealogy.TSpectrum.T113.T113_rationality_declared
#print axioms JurisLean.Genealogy.TSpectrum.T114.T114_hidden_info_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T115.T115_cooperation_declared
#print axioms JurisLean.Genealogy.TSpectrum.T116.T116_multi_issue_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T117.T117_robustness_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T118.T118_stopping_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T119.T119_evaluation_three_way
#print axioms JurisLean.Genealogy.TSpectrum.T120.T120_incentive_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T121.T121_transition_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T122.T122_five_constructors
#print axioms JurisLean.Genealogy.TSpectrum.T123.T123_attack_table_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T124.T124_consistency_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T125.T125_deviation_tracked
#print axioms JurisLean.Genealogy.TSpectrum.T126.T126_tendency_stratified
#print axioms JurisLean.Genealogy.TSpectrum.T127.T127_report_generated

/-! P083 complete (Prop-if version). -/
#print axioms JurisLean.Genealogy.General.P083_insertEvpi_length
#print axioms JurisLean.Genealogy.General.P083_sortEvpi_length
#print axioms JurisLean.Genealogy.General.P083_insertEvpi_preserves_sortedP
#print axioms JurisLean.Genealogy.General.P083_sortEvpi_sortedP
#print axioms JurisLean.Genealogy.General.P083_sortedDesc_witness

-- U06.1 independent finite Bellman and trajectory audit.
#check JurisLean.Candidates.U06_1FiniteBellman20261030.terminal_and_empty_action
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.terminal_and_empty_action
#check JurisLean.Candidates.U06_1FiniteBellman20261030.policy_value_le_bellman
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.policy_value_le_bellman
#check JurisLean.Candidates.U06_1FiniteBellman20261030.greedy_step
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.greedy_step
#check JurisLean.Candidates.U06_1FiniteBellman20261030.greedy_value_eq_bellman
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.greedy_value_eq_bellman
#check JurisLean.Candidates.U06_1FiniteBellman20261030.bellman_full_policy_optimum
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.bellman_full_policy_optimum
#check JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_weight_nonneg
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_weight_nonneg
#check JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_weight_one
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_weight_one
#check JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_law_mass
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_law_mass
#check JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_expectation_eq_policy_value
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.trajectory_expectation_eq_policy_value
#check JurisLean.Candidates.U06_1FiniteBellman20261030.bellman_optimum_of_actual_trajectory_expectation
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.bellman_optimum_of_actual_trajectory_expectation
#check JurisLean.Candidates.U06_1FiniteBellman20261030.policy_value_sub
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.policy_value_sub
#check JurisLean.Candidates.U06_1FiniteBellman20261030.cost_counted_once
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.cost_counted_once
#check JurisLean.Candidates.U06_1FiniteBellman20261030.nonrectangular_bellman_counterexample
#print axioms JurisLean.Candidates.U06_1FiniteBellman20261030.nonrectangular_bellman_counterexample
#check JurisLean.Candidates.Final20261021.Decision.u06_1_value_of_free_information
#print axioms JurisLean.Candidates.Final20261021.Decision.u06_1_value_of_free_information

-- U06.2 mixed equilibrium and fixed bargaining transfer audit.
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.finite_expect_disturbance
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.finite_expect_disturbance
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.finite_expect_affine
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.finite_expect_affine
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.finite_expect_positiveAffine_preference
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.finite_expect_positiveAffine_preference
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.product_pmf_equilibrium_transfer
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.product_pmf_equilibrium_transfer
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.equiv_deviation_equilibrium_transfer
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.equiv_deviation_equilibrium_transfer
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_mixedExtension_expect
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_mixedExtension_expect
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_mixed_equilibrium_transfer
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_mixed_equilibrium_transfer
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_mixedExtension_affine
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_mixedExtension_affine
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_positiveAffine_bestResponse
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.legalGame_positiveAffine_bestResponse
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.added_action_counterexample
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.added_action_counterexample
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.strictMono_expected_preference_reversal
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.strictMono_expected_preference_reversal
#check JurisLean.Candidates.Final20261021.Decision.u06_2_approx_equilibrium_transfer
#print axioms JurisLean.Candidates.Final20261021.Decision.u06_2_approx_equilibrium_transfer
#check JurisLean.Seams.UnifiedEquilExist.legalGame_mixedExtension_eu
#print axioms JurisLean.Seams.UnifiedEquilExist.legalGame_mixedExtension_eu
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargainProfileEquiv_update
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargainProfileEquiv_update
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_allowedDeviation_iff
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_allowedDeviation_iff
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_actions_preserved
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_actions_preserved
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_trace_terminal
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_trace_terminal
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_trace_preserved
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_trace_preserved
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_perfect_information
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_perfect_information
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_publicInfo_preserved
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_publicInfo_preserved
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_deterministic_kernel_preserved
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_deterministic_kernel_preserved
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_delay_loss_formula
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_delay_loss_formula
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_ledger_values
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_ledger_values
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_ledger_payoff_eq
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_ledger_payoff_eq
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_profile_payoff_eq
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_profile_payoff_eq
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_games_eq
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_games_eq
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_treeGame_eu
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_treeGame_eu
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_abstractGame_eu
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_abstractGame_eu
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_bi_profile_payoff
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_bi_profile_payoff
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_bi_all_deviations_nonpositive
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_bi_all_deviations_nonpositive
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_equilibrium_transfer_instance
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_equilibrium_transfer_instance
#check JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_mixed_transfer_instance
#print axioms JurisLean.Candidates.U06_2EquilibriumTransfer20261030.bargain_mixed_transfer_instance

-- U12.3 finite policy learning, MAR, and sequential likelihood-ratio bridges.
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.frozenPolicyAtom_probability
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.frozenPolicyAtom_probability
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_policy_score_measurable
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_policy_score_measurable
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_policy_score_integrable_and_mean
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_policy_score_integrable_and_mean
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.policyOptimizationGap_dominates
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.policyOptimizationGap_dominates
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_find_policy_oracle_on_uniform_event
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_find_policy_oracle_on_uniform_event
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_find_policy_oracle_probability
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_find_policy_oracle_probability
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_find_frozen_policyValue_probability
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_find_frozen_policyValue_probability
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.clipped_weighted_expectation_exact
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.clipped_weighted_expectation_exact
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_policy_clipping_bias
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.actual_policy_clipping_bias
#check JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.zero_bound_policy_scores_and_regret
#print axioms JurisLean.Candidates.U12_3MeasuredPolicyBridge20261030.zero_bound_policy_scores_and_regret
#check JurisLean.Candidates.U12_3MARSequential20261030.finiteMARRow_factorization
#print axioms JurisLean.Candidates.U12_3MARSequential20261030.finiteMARRow_factorization
#check JurisLean.Candidates.U12_3MARSequential20261030.mar_generated_row_independent
#print axioms JurisLean.Candidates.U12_3MARSequential20261030.mar_generated_row_independent
#check JurisLean.Candidates.U12_3MARSequential20261030.mar_weighted_sum
#print axioms JurisLean.Candidates.U12_3MARSequential20261030.mar_weighted_sum
#check JurisLean.Candidates.U12_3MARSequential20261030.mar_visible_score_expectation
#print axioms JurisLean.Candidates.U12_3MARSequential20261030.mar_visible_score_expectation
#check JurisLean.Candidates.U12_3MARSequential20261030.mar_visible_score_integral
#print axioms JurisLean.Candidates.U12_3MARSequential20261030.mar_visible_score_integral
#check JurisLean.Candidates.U12_3MARSequential20261030.mar_reported_score_joint_weight
#print axioms JurisLean.Candidates.U12_3MARSequential20261030.mar_reported_score_joint_weight
#check JurisLean.Candidates.PolicyEvaluation20261027.bounded_policy_score_uniform
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.bounded_policy_score_uniform
#check JurisLean.Candidates.PolicyEvaluation20261027.empirical_policy_winner_regret
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.empirical_policy_winner_regret
#check JurisLean.Candidates.PolicyEvaluation20261027.bounded_policy_winner_probability
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.bounded_policy_winner_probability
#check JurisLean.Candidates.PolicyEvaluation20261027.finite_policy_ipw
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.finite_policy_ipw
#check JurisLean.Candidates.Final20261021.Policy.u12_1_finite_ipw
#print axioms JurisLean.Candidates.Final20261021.Policy.u12_1_finite_ipw
#check JurisLean.Candidates.Final20261021.Policy.u12_3_clipped_bias
#print axioms JurisLean.Candidates.Final20261021.Policy.u12_3_clipped_bias
#check JurisLean.Candidates.PolicyEvaluation20261027.rational_clipping_loss
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.rational_clipping_loss
#check JurisLean.Candidates.PolicyEvaluation20261027.finite_clipping_bias_bound
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.finite_clipping_bias_bound
#check JurisLean.Candidates.LearningRisk20261027.u01_1_uniform_event_erm_oracle
#print axioms JurisLean.Candidates.LearningRisk20261027.u01_1_uniform_event_erm_oracle
#check JurisLean.Candidates.LearningFiniteClass20261027.u01_1_iid_approximate_erm
#print axioms JurisLean.Candidates.LearningFiniteClass20261027.u01_1_iid_approximate_erm
#check JurisLean.Candidates.LearningERM20261027.empiricalScore_cast
#print axioms JurisLean.Candidates.LearningERM20261027.empiricalScore_cast
#check JurisLean.Candidates.MeasuredPolicy20261027.supported_scores_are_bounded
#print axioms JurisLean.Candidates.MeasuredPolicy20261027.supported_scores_are_bounded
#check JurisLean.Candidates.MeasuredPolicy20261027.selected_policy_reads_numeric_bounds_and_permission
#print axioms JurisLean.Candidates.MeasuredPolicy20261027.selected_policy_reads_numeric_bounds_and_permission
#check JurisLean.Candidates.MeasuredPolicy20261027.actual_policy_advice_confidence
#print axioms JurisLean.Candidates.MeasuredPolicy20261027.actual_policy_advice_confidence
#check JurisLean.Candidates.U12_3SequentialFinite20261030.sequentialLaw_step_mass
#print axioms JurisLean.Candidates.U12_3SequentialFinite20261030.sequentialLaw_step_mass
#check JurisLean.Candidates.U12_3SequentialFinite20261030.sequential_mass_transport
#print axioms JurisLean.Candidates.U12_3SequentialFinite20261030.sequential_mass_transport
#check JurisLean.Candidates.U12_3SequentialFinite20261030.sequential_expectation_transport
#print axioms JurisLean.Candidates.U12_3SequentialFinite20261030.sequential_expectation_transport
#check JurisLean.Candidates.U12_3SequentialFinite20261030.sequential_integral_transport
#print axioms JurisLean.Candidates.U12_3SequentialFinite20261030.sequential_integral_transport

#check JurisLean.Candidates.U13_4ColdStartFallback20261030.audited_success_reads_actual_inputs
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.audited_success_reads_actual_inputs
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.prior_success_is_declared
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.prior_success_is_declared
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.description_success_reads_measurements
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.description_success_reads_measurements
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.sample_success_reads_actual_mean
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.sample_success_reads_actual_mean
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.selected_prediction_has_executed_source
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.selected_prediction_has_executed_source
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.missing_personal_preserves_fallbacks
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.missing_personal_preserves_fallbacks
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.no_valid_source_unknown
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.no_valid_source_unknown
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.normative_query_uses_only_G
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.normative_query_uses_only_G
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.audited_prediction_risk_under_existing_conditions
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.audited_prediction_risk_under_existing_conditions
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.sample_prediction_error_under_existing_conditions
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.sample_prediction_error_under_existing_conditions
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.original_fee_service_example
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.original_fee_service_example
#check JurisLean.Candidates.U13_4ColdStartFallback20261030.original_unknown_win_rate_service_example
#print axioms JurisLean.Candidates.U13_4ColdStartFallback20261030.original_unknown_win_rate_service_example
#check JurisLean.Candidates.Final20261021.RSI.u13_1_noninterference
#print axioms JurisLean.Candidates.Final20261021.RSI.u13_1_noninterference
#check JurisLean.Candidates.Final20261021.RSI.u13_4_missing_checkpoint_no_default
#print axioms JurisLean.Candidates.Final20261021.RSI.u13_4_missing_checkpoint_no_default
#check JurisLean.Candidates.SampleCalibrationConsumer20261027.prediction_reads_actual_fitted_table
#print axioms JurisLean.Candidates.SampleCalibrationConsumer20261027.prediction_reads_actual_fitted_table
#check JurisLean.Candidates.SampleCalibrationConsumer20261027.actual_certificate_consumes_population_risk_bound
#print axioms JurisLean.Candidates.SampleCalibrationConsumer20261027.actual_certificate_consumes_population_risk_bound
#check JurisLean.Candidates.SampleCalibrationConsumer20261027.radius_verification_sound
#print axioms JurisLean.Candidates.SampleCalibrationConsumer20261027.radius_verification_sound
#check JurisLean.Candidates.LearningBoundary20261027.u01_3_two_worlds_same_training_uncontrolled_deployment
#print axioms JurisLean.Candidates.LearningBoundary20261027.u01_3_two_worlds_same_training_uncontrolled_deployment

/-! U01.4 original finite-witness source audit. The existing two-world pair above is not duplicated. -/
#check JurisLean.Candidates.LearningBoundary20261027.pointWeight_is_probability
#print axioms JurisLean.Candidates.LearningBoundary20261027.pointWeight_is_probability
#check JurisLean.Candidates.LearningBoundary20261027.pointPopulationRisk_eq
#print axioms JurisLean.Candidates.LearningBoundary20261027.pointPopulationRisk_eq
#check JurisLean.Candidates.LearningBoundary20261027.actualConstantFit_value
#print axioms JurisLean.Candidates.LearningBoundary20261027.actualConstantFit_value
#check JurisLean.Candidates.LearningBoundary20261027.u01_3_actual_fit_zero_train_one_deploy
#print axioms JurisLean.Candidates.LearningBoundary20261027.u01_3_actual_fit_zero_train_one_deploy
#check JurisLean.Candidates.LearningBoundary20261027.u01_6_perfect_fit_does_not_supply_authorization
#print axioms JurisLean.Candidates.LearningBoundary20261027.u01_6_perfect_fit_does_not_supply_authorization
#check JurisLean.Candidates.LearningDependence20261027.u01_4_independent_empirical_mean_variance
#print axioms JurisLean.Candidates.LearningDependence20261027.u01_4_independent_empirical_mean_variance
#check JurisLean.Candidates.LearningDependence20261027.u01_4_copied_empirical_mean_variance
#print axioms JurisLean.Candidates.LearningDependence20261027.u01_4_copied_empirical_mean_variance
#check JurisLean.Candidates.LearningDependence20261027.u01_4_concrete_common_cause_counterexample
#print axioms JurisLean.Candidates.LearningDependence20261027.u01_4_concrete_common_cause_counterexample
#check JurisLean.Candidates.Final20261021.Learning.grouped_unit_not_split
#print axioms JurisLean.Candidates.Final20261021.Learning.grouped_unit_not_split

/-! U11.1 source audit additions. Existing U12.3 proof pairs are already present above. -/
#check JurisLean.Candidates.U11_1NamedCausalBridge20261030.consistency_from_version_and_exposure
#print axioms JurisLean.Candidates.U11_1NamedCausalBridge20261030.consistency_from_version_and_exposure
#check JurisLean.Candidates.U11_1NamedCausalBridge20261030.observed_cell_mean_eq_potential
#print axioms JurisLean.Candidates.U11_1NamedCausalBridge20261030.observed_cell_mean_eq_potential
#check JurisLean.Candidates.U11_1NamedCausalBridge20261030.finite_g_formula_from_conditions
#print axioms JurisLean.Candidates.U11_1NamedCausalBridge20261030.finite_g_formula_from_conditions
#check JurisLean.Candidates.U11_1OriginalInstances20261030.original11_2_bernoulli_prediction_checks
#print axioms JurisLean.Candidates.U11_1OriginalInstances20261030.original11_2_bernoulli_prediction_checks
#check JurisLean.Candidates.U11_1OriginalInstances20261030.original11_6_same_behavior_different_constraints
#print axioms JurisLean.Candidates.U11_1OriginalInstances20261030.original11_6_same_behavior_different_constraints
#check JurisLean.Candidates.U11_1OriginalInstances20261030.original04_4_two_feasible_endpoints
#print axioms JurisLean.Candidates.U11_1OriginalInstances20261030.original04_4_two_feasible_endpoints
#check JurisLean.Candidates.U11_1OriginalInstances20261030.original04_4_mcar_recovers
#print axioms JurisLean.Candidates.U11_1OriginalInstances20261030.original04_4_mcar_recovers
#check JurisLean.Candidates.U11_1OriginalInstances20261030.original04_4_compatible_endpoints_not_singleton
#print axioms JurisLean.Candidates.U11_1OriginalInstances20261030.original04_4_compatible_endpoints_not_singleton

/-! U04.4 actual equicorrelated variance and effective-count targets. The reused common-cause theorem is audited above. -/
#check JurisLean.Candidates.EquicorrelatedMean20261030.equicorrelated_mean_variance
#print axioms JurisLean.Candidates.EquicorrelatedMean20261030.equicorrelated_mean_variance
#check JurisLean.Candidates.EquicorrelatedMean20261030.equicorrelated_mean_branches
#print axioms JurisLean.Candidates.EquicorrelatedMean20261030.equicorrelated_mean_branches
#check JurisLean.Candidates.EquicorrelatedMean20261030.fair_coin_complement_witness
#print axioms JurisLean.Candidates.EquicorrelatedMean20261030.fair_coin_complement_witness

/-! U12.1 source audit additions. -/
#check JurisLean.Candidates.U12_1CausalPolicyBridge20261030.finite_action_causal_ipw
#print axioms JurisLean.Candidates.U12_1CausalPolicyBridge20261030.finite_action_causal_ipw
#check JurisLean.Candidates.U12_1CausalPolicyBridge20261030.actual_measured_policy_causal_value
#print axioms JurisLean.Candidates.U12_1CausalPolicyBridge20261030.actual_measured_policy_causal_value
#check JurisLean.Candidates.U12_1OriginalInstances20261030.original12_3_real_support_range
#print axioms JurisLean.Candidates.U12_1OriginalInstances20261030.original12_3_real_support_range
#check JurisLean.Candidates.U12_1OriginalInstances20261030.original12_6_behavior_only_cannot_recover_both
#print axioms JurisLean.Candidates.U12_1OriginalInstances20261030.original12_6_behavior_only_cannot_recover_both
#check JurisLean.Candidates.U12_1OriginalInstances20261030.original12_6_proxy_gain_true_loss
#print axioms JurisLean.Candidates.U12_1OriginalInstances20261030.original12_6_proxy_gain_true_loss

/-! U10.1 source audit additions. Reused authorization/temporal/trace declarations are already audited above. -/
#check JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.evaluated_rules_use_actual_environment
#print axioms JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.evaluated_rules_use_actual_environment
#check JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.continued_protocol_refines_actual_calls
#print axioms JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.continued_protocol_refines_actual_calls
#check JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.stopped_protocol_keeps_committed_refresh
#print axioms JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.stopped_protocol_keeps_committed_refresh
#check JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.reported_protocol_post_has_actual_path
#print axioms JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.reported_protocol_post_has_actual_path
#check JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.internal_refresh_rechecks_before_continuation
#print axioms JurisLean.Candidates.U10_1RefreshRuleProtocol20261030.internal_refresh_rechecks_before_continuation
#check JurisLean.Candidates.BusinessMeasurement20261027.measurement_reads_actual_state_and_rows
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.measurement_reads_actual_state_and_rows
#check JurisLean.Candidates.BusinessMeasurement20261027.negative_requires_complete_closed_window
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.negative_requires_complete_closed_window
#check JurisLean.Candidates.BusinessMeasurement20261027.duplicate_events_refused
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.duplicate_events_refused
#check JurisLean.Candidates.BusinessMeasurement20261027.revocation_does_not_supply_defect_measurement
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.revocation_does_not_supply_defect_measurement
#check JurisLean.Candidates.BusinessMeasurement20261027.original_appeal_frequencies
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.original_appeal_frequencies
#check JurisLean.Candidates.BusinessMeasurement20261027.unknown_appeal_labels_have_sharp_bounds
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.unknown_appeal_labels_have_sharp_bounds
#check JurisLean.Candidates.BusinessMeasurement20261027.appeal_observations_cannot_identify_population_rate
#print axioms JurisLean.Candidates.BusinessMeasurement20261027.appeal_observations_cannot_identify_population_rate
#check JurisLean.Candidates.CausalSelection20261027.full_selection_kernel_normalized
#print axioms JurisLean.Candidates.CausalSelection20261027.full_selection_kernel_normalized
#check JurisLean.Candidates.CausalSelection20261027.full_selection_kernel_nonnegative
#print axioms JurisLean.Candidates.CausalSelection20261027.full_selection_kernel_nonnegative
#check JurisLean.Candidates.CausalSelection20261027.selected_weight_recovery
#print axioms JurisLean.Candidates.CausalSelection20261027.selected_weight_recovery
#check JurisLean.Candidates.CausalSelection20261027.selected_database_requires_population_normalization
#print axioms JurisLean.Candidates.CausalSelection20261027.selected_database_requires_population_normalization
#check JurisLean.Candidates.CausalSelection20261027.selection_countermodels_have_identical_visible_law
#print axioms JurisLean.Candidates.CausalSelection20261027.selection_countermodels_have_identical_visible_law
#check JurisLean.Candidates.CausalSelection20261027.selected_association_is_not_population_effect
#print axioms JurisLean.Candidates.CausalSelection20261027.selected_association_is_not_population_effect
#check JurisLean.Candidates.CausalSelection20261027.no_visible_law_estimator_identifies_both
#print axioms JurisLean.Candidates.CausalSelection20261027.no_visible_law_estimator_identifies_both
#check JurisLean.Candidates.CausalSelection20261027.transport_requires_overlap_and_mean_stability
#print axioms JurisLean.Candidates.CausalSelection20261027.transport_requires_overlap_and_mean_stability
#check JurisLean.Candidates.CausalSelection20261027.actual_transport_reweights_the_target
#print axioms JurisLean.Candidates.CausalSelection20261027.actual_transport_reweights_the_target
#check JurisLean.Candidates.CausalSelection20261027.source_and_target_mix_do_not_identify_new_effect
#print axioms JurisLean.Candidates.CausalSelection20261027.source_and_target_mix_do_not_identify_new_effect
#check JurisLean.Candidates.PolicyEvaluation20261027.unsupported_value_bounds
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.unsupported_value_bounds
#check JurisLean.Candidates.PolicyEvaluation20261027.support_gap_endpoints_observationally_compatible
#print axioms JurisLean.Candidates.PolicyEvaluation20261027.support_gap_endpoints_observationally_compatible
#check JurisLean.Candidates.MeasuredPolicy20261027.measured_policy_pipeline_reads_actual_measurement
#print axioms JurisLean.Candidates.MeasuredPolicy20261027.measured_policy_pipeline_reads_actual_measurement
#check JurisLean.Candidates.MeasuredPolicy20261027.advice_consumes_actual_measured_values_and_allowed_policy
#print axioms JurisLean.Candidates.MeasuredPolicy20261027.advice_consumes_actual_measured_values_and_allowed_policy

/-! U02.4 source audit additions. -/
#check JurisLean.Candidates.U02_4ExternalConditionRisk20261030.finite_prefix_external_condition_bound
#print axioms JurisLean.Candidates.U02_4ExternalConditionRisk20261030.finite_prefix_external_condition_bound
#check JurisLean.Candidates.U02_4ExternalConditionRisk20261030.countable_prefix_external_condition_bound
#print axioms JurisLean.Candidates.U02_4ExternalConditionRisk20261030.countable_prefix_external_condition_bound

/-! U04.1 positive-real Beta, future-channel, and finite probability targets. -/
#check JurisLean.Candidates.BetaFutureSampling20261031.half_copy_kernel_realizes_generation
#print axioms JurisLean.Candidates.BetaFutureSampling20261031.half_copy_kernel_realizes_generation
#check JurisLean.Candidates.BetaFutureSampling20261031.beta_future_success_of_channel
#print axioms JurisLean.Candidates.BetaFutureSampling20261031.beta_future_success_of_channel
#check JurisLean.Candidates.BetaFutureSampling20261031.half_copy_exchangeable_counterexample
#print axioms JurisLean.Candidates.BetaFutureSampling20261031.half_copy_exchangeable_counterexample
#check JurisLean.Candidates.BetaFutureSampling20261031.beta_future_success_of_conditional_independence
#print axioms JurisLean.Candidates.BetaFutureSampling20261031.beta_future_success_of_conditional_independence
#check JurisLean.Candidates.BernoulliMeanInstance20261031.iid_bernoulli_mean_two_tail
#print axioms JurisLean.Candidates.BernoulliMeanInstance20261031.iid_bernoulli_mean_two_tail
#check JurisLean.Candidates.BetaEnclosureInstance20261031.actual_beta_integrals_enclosure
#print axioms JurisLean.Candidates.BetaEnclosureInstance20261031.actual_beta_integrals_enclosure

/-! U05.1 exchangeable finite marginal conformal coverage targets. -/
#check JurisLean.Candidates.ExchangeableRank20261031.rank_order_statistic_core
#print axioms JurisLean.Candidates.ExchangeableRank20261031.rank_order_statistic_core
#check JurisLean.Candidates.ExchangeableRank20261031.iid_auxiliary_rank_prefix
#print axioms JurisLean.Candidates.ExchangeableRank20261031.iid_auxiliary_rank_prefix
#check JurisLean.Candidates.ExchangeableRank20261031.exchangeable_split_conformal_coverage
#print axioms JurisLean.Candidates.ExchangeableRank20261031.exchangeable_split_conformal_coverage
#check JurisLean.Candidates.ExchangeableRank20261031.scored_sample_split_conformal_coverage
#print axioms JurisLean.Candidates.ExchangeableRank20261031.scored_sample_split_conformal_coverage
#check JurisLean.Candidates.ExchangeableRank20261031.finite_group_and_deployment_boundaries
#print axioms JurisLean.Candidates.ExchangeableRank20261031.finite_group_and_deployment_boundaries
#check JurisLean.Candidates.GroupedConformalInstance20261031.group_conditional_split_conformal_coverage
#print axioms JurisLean.Candidates.GroupedConformalInstance20261031.group_conditional_split_conformal_coverage

/-! Original-question 02 finite harness and proof-checker instances. -/
#check JurisLean.Candidates.HarnessOriginalInstances20261031.stale_resource_checks_do_not_compose
#print axioms JurisLean.Candidates.HarnessOriginalInstances20261031.stale_resource_checks_do_not_compose
#check JurisLean.Candidates.HarnessOriginalInstances20261031.preparation_failure_frame_and_unknown_commit
#print axioms JurisLean.Candidates.HarnessOriginalInstances20261031.preparation_failure_frame_and_unknown_commit
#check JurisLean.Candidates.HarnessOriginalInstances20261031.hidden_permissions_force_refusal
#print axioms JurisLean.Candidates.HarnessOriginalInstances20261031.hidden_permissions_force_refusal
#check JurisLean.Candidates.HarnessOriginalInstances20261031.finite_gate_has_nonempty_safe_instance
#print axioms JurisLean.Candidates.HarnessOriginalInstances20261031.finite_gate_has_nonempty_safe_instance
#check JurisLean.Candidates.HarnessOriginalInstances20261031.checked_trace_does_not_supply_primitive_truth
#print axioms JurisLean.Candidates.HarnessOriginalInstances20261031.checked_trace_does_not_supply_primitive_truth

/-! Original-question 06.4 finite conditional information value. -/
#check JurisLean.Candidates.U06_4ConditionalInformation20261031.finite_conditional_value_of_information
#print axioms JurisLean.Candidates.U06_4ConditionalInformation20261031.finite_conditional_value_of_information
#check JurisLean.Candidates.U06_4ConditionalInformation20261031.finite_robust_information_monotone
#print axioms JurisLean.Candidates.U06_4ConditionalInformation20261031.finite_robust_information_monotone

/-! Archived U06.5 noisy-signal and bargaining instances. -/
#check JurisLean.Candidates.U06_5OriginalModels20261031.signal_joint_law
#print axioms JurisLean.Candidates.U06_5OriginalModels20261031.signal_joint_law
#check JurisLean.Candidates.U06_5OriginalModels20261031.signal_information_values
#print axioms JurisLean.Candidates.U06_5OriginalModels20261031.signal_information_values
#check JurisLean.Candidates.U06_5OriginalModels20261031.bargain_backward_induction
#print axioms JurisLean.Candidates.U06_5OriginalModels20261031.bargain_backward_induction

/-! U00 original conditional composition and current source-to-action path. -/
#check JurisLean.Candidates.U00ActualSourceProtocol20261031.source_failure_is_retained
#print axioms JurisLean.Candidates.U00ActualSourceProtocol20261031.source_failure_is_retained
#check JurisLean.Candidates.U00ActualSourceProtocol20261031.successful_joint_source_is_actual_current_rule_input
#print axioms JurisLean.Candidates.U00ActualSourceProtocol20261031.successful_joint_source_is_actual_current_rule_input
#check JurisLean.Candidates.U00ActualStatisticalJoin20261031.sample_packet_reads_actual_column
#print axioms JurisLean.Candidates.U00ActualStatisticalJoin20261031.sample_packet_reads_actual_column
#check JurisLean.Candidates.U00ActualStatisticalJoin20261031.sampled_request_reads_actual_blocks
#print axioms JurisLean.Candidates.U00ActualStatisticalJoin20261031.sampled_request_reads_actual_blocks
#check JurisLean.Candidates.U00ActualStatisticalJoin20261031.actual_chosen_and_loaded_joint_confidence
#print axioms JurisLean.Candidates.U00ActualStatisticalJoin20261031.actual_chosen_and_loaded_joint_confidence
#check JurisLean.Candidates.U00RoundPostBridge20261031.fresh_round_post_service_is_actual_activation
#print axioms JurisLean.Candidates.U00RoundPostBridge20261031.fresh_round_post_service_is_actual_activation
#check JurisLean.Candidates.U00RoundPostBridge20261031.actual_round_choice_transports_to_activation_projection
#print axioms JurisLean.Candidates.U00RoundPostBridge20261031.actual_round_choice_transports_to_activation_projection
#check JurisLean.Candidates.U00RSICandidateBridge20261031.personal_producer_preserves_actual_frame
#print axioms JurisLean.Candidates.U00RSICandidateBridge20261031.personal_producer_preserves_actual_frame
#check JurisLean.Candidates.U00RSICandidateBridge20261031.actual_personal_round_uses_native_entry
#print axioms JurisLean.Candidates.U00RSICandidateBridge20261031.actual_personal_round_uses_native_entry
#check JurisLean.Candidates.U00RSICandidateBridge20261031.native_pending_binds_actual_parent_and_sample
#print axioms JurisLean.Candidates.U00RSICandidateBridge20261031.native_pending_binds_actual_parent_and_sample
#check JurisLean.Candidates.U00MeasuredRSIEntry20261031.actual_policy_log_recovers_full_observation
#print axioms JurisLean.Candidates.U00MeasuredRSIEntry20261031.actual_policy_log_recovers_full_observation
#check JurisLean.Candidates.U00MeasuredRSIEntry20261031.actual_continuation_binds_accepted_row_and_native_entry
#print axioms JurisLean.Candidates.U00MeasuredRSIEntry20261031.actual_continuation_binds_accepted_row_and_native_entry
#check JurisLean.Candidates.U00MeasuredRSIEntry20261031.personal_continuation_observes_without_reexecuting
#print axioms JurisLean.Candidates.U00MeasuredRSIEntry20261031.personal_continuation_observes_without_reexecuting
#check JurisLean.Candidates.U00SourcePersonalEpisode20261031.accepted_query_checks_every_retained_branch
#print axioms JurisLean.Candidates.U00SourcePersonalEpisode20261031.accepted_query_checks_every_retained_branch
#check JurisLean.Candidates.U00SourcePersonalEpisode20261031.actual_source_head_enters_personal_continuation
#print axioms JurisLean.Candidates.U00SourcePersonalEpisode20261031.actual_source_head_enters_personal_continuation
#check JurisLean.Candidates.U00SourcePersonalEpisode20261031.selected_personal_source_plan_reuses_actual_source_validation
#print axioms JurisLean.Candidates.U00SourcePersonalEpisode20261031.selected_personal_source_plan_reuses_actual_source_validation
#check JurisLean.Candidates.U00SourcePersonalEpisode20261031.reported_refresh_retains_actual_business_result
#print axioms JurisLean.Candidates.U00SourcePersonalEpisode20261031.reported_refresh_retains_actual_business_result
#check JurisLean.Candidates.U00SourcePersonalEpisode20261031.actual_source_action_refresh_then_personal_continuation
#print axioms JurisLean.Candidates.U00SourcePersonalEpisode20261031.actual_source_action_refresh_then_personal_continuation
#check JurisLean.Candidates.U00ActualAssessmentChoice20261031.actual_assessment_and_next_action_joint_confidence
#print axioms JurisLean.Candidates.U00ActualAssessmentChoice20261031.actual_assessment_and_next_action_joint_confidence
#check JurisLean.Candidates.U00SourcePersonalEpisode20261031.runRefreshedPersonalSource
#check JurisLean.Candidates.U00ActualStatisticalJoin20261031.samplePacket
#check JurisLean.Candidates.U00ActualStatisticalJoin20261031.sampledRequest

/-! Original-question 03.2-03.6 finite boundary supplement. -/
#check JurisLean.Candidates.CompilerOriginalBoundaries20261031.highest_score_selection_can_create_nonrobust_fact
#print axioms JurisLean.Candidates.CompilerOriginalBoundaries20261031.highest_score_selection_can_create_nonrobust_fact
#check JurisLean.Candidates.CompilerOriginalBoundaries20261031.identical_fingerprints_do_not_supply_source_truth
#print axioms JurisLean.Candidates.CompilerOriginalBoundaries20261031.identical_fingerprints_do_not_supply_source_truth
#check JurisLean.Candidates.CompilerOriginalBoundaries20261031.negation_changes_meaning_and_finite_interface_keeps_ambiguity
#print axioms JurisLean.Candidates.CompilerOriginalBoundaries20261031.negation_changes_meaning_and_finite_interface_keeps_ambiguity

/-! Original-question U06.5 finite observation supplement. -/
#check JurisLean.Candidates.U06_5FiniteObservationInstance20261031.actual_information_states_and_options
#print axioms JurisLean.Candidates.U06_5FiniteObservationInstance20261031.actual_information_states_and_options
#check JurisLean.Candidates.U06_5FiniteObservationInstance20261031.actual_purchase_trajectory_and_single_cost
#print axioms JurisLean.Candidates.U06_5FiniteObservationInstance20261031.actual_purchase_trajectory_and_single_cost
#check JurisLean.Candidates.U06_5FiniteObservationInstance20261031.actual_nonanticipating_trajectory_optimum
#print axioms JurisLean.Candidates.U06_5FiniteObservationInstance20261031.actual_nonanticipating_trajectory_optimum

-- Review20261110: actual declared targets, promoted after module CI.
#print axioms LegalMath.FiniteHorizon.Examples.private_bits_kuhn
#print axioms LegalMath.FiniteHorizon.Examples.private_bits_supported
#print axioms LegalMath.FiniteHorizon.Examples.private_information_hidden
#print axioms LegalMath.FiniteHorizon.Examples.terminal_private_record_retained
#print axioms LegalMath.FiniteHorizon.Game.behavioral_to_mixed
#print axioms LegalMath.FiniteHorizon.Game.localSupportSignatureFull
#print axioms LegalMath.FiniteHorizon.Game.mixed_to_behavioral
#print axioms LegalMath.FiniteHorizon.Game.native_behavioral_to_mixed
#print axioms LegalMath.FiniteHorizon.Game.native_mixed_to_behavioral
#print axioms LegalMath.FiniteHorizon.Game.noNontrivialInfoStateRepeat
#print axioms LegalMath.FiniteHorizon.Game.runDist_nativeLaw
#print axioms LegalMath.FiniteHorizon.Game.stepActionDeterminism
#print axioms LegalMath.FiniteHorizon.Game.support_iff_req
#print axioms LegalMath20261108.BoundedRecall.action_type_preserved
#print axioms LegalMath20261108.BoundedRecall.core_carrier_finite
#print axioms LegalMath20261108.BoundedRecall.from_toFiniteRecord
#print axioms LegalMath20261108.BoundedRecall.terminal_action_subsingleton
#print axioms LegalMath20261108.BoundedRecall.toFiniteRecord_injective
#print axioms LegalMath20261108.BoundedRecall.to_fromFiniteRecord
#print axioms LegalMath20261108.ClosedLoop.RepaymentExample.crossed_pair_mass_zero
#print axioms LegalMath20261108.ClosedLoop.RepaymentExample.next_policy_values
#print axioms LegalMath20261108.ClosedLoop.complete_prefix_joint
#print axioms LegalMath20261108.ClosedLoop.full_path_unique
#print axioms LegalMath20261108.ClosedLoop.history_iteration_projection
#print axioms LegalMath20261108.ClosedLoop.history_marginal
#print axioms LegalMath20261108.ClosedLoop.history_path_marginal
#print axioms LegalMath20261108.ClosedLoop.history_step_projection
#print axioms LegalMath20261108.ClosedLoop.learning_marginal
#print axioms LegalMath20261108.ClosedLoop.nextAction_apply
#print axioms LegalMath20261108.ClosedLoop.pathLaw_marginal
#print axioms LegalMath20261108.ClosedLoop.step_lintegral
#print axioms LegalMath20261108.ClosedLoop.step_normalized
#print axioms LegalMath20261108.SequentialFeedback.example_geometric_bound
#print axioms LegalMath20261108.SequentialFeedback.example_weighted_contraction
#print axioms LegalMath20261108.SequentialFeedback.sequential_gain
#print axioms LegalMath20261108.SequentialFeedback.sequential_max_bound
#print axioms LegalMath20261108.UnifiedFeedbackBridge.full_history_mean_geometric_bound
#print axioms LegalMath20261108.UnifiedFeedbackBridge.law_mean_geometric_bound
#print axioms LegalMath20261108.UnifiedFeedbackBridge.mean_law
#print axioms LegalMath20261108.UnifiedFeedbackBridge.step_two_atoms
#print axioms LegalMath20261109.BusinessProcess.accepted_advice_is_visible_and_permitted
#print axioms LegalMath20261109.BusinessProcess.accepted_measurement_sources
#print axioms LegalMath20261109.BusinessProcess.actual_law_preserves_invariant
#print axioms LegalMath20261109.BusinessProcess.actual_post_commutes
#print axioms LegalMath20261109.BusinessProcess.actual_step_law
#print axioms LegalMath20261109.BusinessProcess.finite_sequence_catalog
#print axioms LegalMath20261109.BusinessProcess.replay_invariant
#print axioms LegalMath20261109.FiniteGameFeedback.fair_mixedLaw_fullReplay
#print axioms LegalMath20261109.FiniteGameFeedback.fair_nativeLaw_fullReplay
#print axioms LegalMath20261109.FiniteGameFeedback.fair_nativeLaw_full_path
#print axioms LegalMath20261109.FiniteGameFeedback.fair_nativeStep_fullReplay
#print axioms LegalMath20261109.FiniteGameFeedback.fullReplay_injective
#print axioms LegalMath20261109.FiniteGameFeedback.kuhn_joint_history_learning
#print axioms LegalMath20261109.FiniteGameFeedback.mixedLaw_replay
#print axioms LegalMath20261109.FiniteGameFeedback.nativeLaw_replay
#print axioms LegalMath20261109.FiniteGameFeedback.nativeStep_replay
#print axioms LegalMath20261109.FiniteGameFeedback.native_mean_geometric_bound
#print axioms LegalMath20261109.FiniteGameFeedback.native_path_marginal
#print axioms LegalMath20261109.FiniteGameFeedback.privateParameter_observe
#print axioms LegalMath20261109.FiniteGameFeedback.replay_advance
#print axioms LegalMath20261109.OriginalModel.business_payoff_from_xi
#print axioms LegalMath20261109.OriginalModel.business_payoff_identity
#print axioms LegalMath20261109.OriginalModel.joint_realization
#print axioms LegalMath20261109.OriginalModel.snapshot_bounds
#print axioms LegalMath20261109.PosteriorLaw.actual_Q_from_xi
#print axioms LegalMath20261109.PosteriorLaw.actual_payoff_from_same_xi
#print axioms LegalMath20261109.PosteriorLaw.afterQ_embed
#print axioms LegalMath20261109.PosteriorLaw.informative_evidence_joint_readout
#print axioms LegalMath20261109.PosteriorLaw.informative_evidence_realizes_actual_Q
#print axioms LegalMath20261109.PosteriorLaw.payoff_preserves_cash_encoding
#print axioms LegalMath20261109.PosteriorLaw.probabilityQ_embed
#print axioms LegalMath20261109.PosteriorLaw.xi_outcome_marginal
#print axioms LegalMath20261109.TrainedDecision.actual_fit_prediction_bound
#print axioms LegalMath20261109.TrainedDecision.actual_iid_risk_event
#print axioms LegalMath20261109.TrainedDecision.actual_iid_training_to_legal_decision
#print axioms LegalMath20261109.TrainedDecision.actual_training_to_legal_decision
#print axioms LegalMath20261109.TrainedDecision.computed_iid_decision_bound
#print axioms LegalMath20261109.TrainedDecision.decision_regret
#print axioms LegalMath20261109.TrainedDecision.original_network_represents_response
#print axioms LegalMath20261109.TrainedDecision.payoff_error
#print axioms LegalMath20261109.TrainedDecision.realizedRadius_uniform
#print axioms LegalMath20261109.TrainedDecision.risk_excess
#print axioms LegalMath20261110.BusinessTransport.O1_proved
#print axioms LegalMath20261110.BusinessTransport.O2_proved
#print axioms LegalMath20261110.BusinessTransport.O3_proved
#print axioms LegalMath20261110.BusinessTransport.O4_proved
#print axioms LegalMath20261110.BusinessTransport.O5_proved
#print axioms LegalMath20261110.BusinessTransport.invariant_transport
#print axioms LegalMath20261110.BusinessTransport.kernel_transport
#print axioms LegalMath20261110.BusinessTransport.original_business_legal_path
#print axioms LegalMath20261110.BusinessTransport.original_feedback_no_leak
#print axioms LegalMath20261110.BusinessTransport.original_record_count_once
#print axioms LegalMath20261110.BusinessTransport.readout_transport
#print axioms LegalMath20261110.BusinessTransport.run_transport
#print axioms LegalMath20261110.BusinessTransport.transport_theorem
#print axioms LegalMath20261110.DelayAugmentation.completes_after_delay
#print axioms LegalMath20261110.DelayAugmentation.completion_at_time
#print axioms LegalMath20261110.DelayAugmentation.completion_update_eq
#print axioms LegalMath20261110.DelayAugmentation.delayed_markov
#print axioms LegalMath20261110.DelayAugmentation.pending_is_needed_for_reduced_state
#print axioms LegalMath20261110.DelayAugmentation.queueAt_entry
#print axioms LegalMath20261110.FeedbackW1.actual_kernel_atoms
#print axioms LegalMath20261110.FeedbackW1.cost_nonneg
#print axioms LegalMath20261110.FeedbackW1.coupling_marginals
#print axioms LegalMath20261110.FeedbackW1.dstar_triangle
#print axioms LegalMath20261110.FeedbackW1.monotone_admissible
#print axioms LegalMath20261110.FeedbackW1.one_step_contraction
#print axioms LegalMath20261110.FeedbackW1.w1_contraction
#print axioms LegalMath20261110.InvariantClosure.ae_invariant_iterations
#print axioms LegalMath20261110.InvariantClosure.ae_invariant_path
#print axioms LegalMath20261110.InvariantClosure.designated_action_keeps_state
#print axioms LegalMath20261110.InvariantClosure.single_action_counterexample
#print axioms LegalMath20261110.ObservationBridge.doob_dynkin
#print axioms LegalMath20261110.ObservationBridge.factored_no_leak
#print axioms LegalMath20261110.ObservationBridge.leak_counterexample
#print axioms LegalMath20261110.ObservationBridge.leak_has_no_factor
#print axioms LegalMath20261110.ObservationBridge.measurable_no_leak
#print axioms LegalMath20261110.ObservationBridge.no_leak
#print axioms LegalMath20261110.OccurrenceHistory.append_injective
#print axioms LegalMath20261110.OccurrenceHistory.append_prefix
#print axioms LegalMath20261110.OccurrenceHistory.append_wellFormed
#print axioms LegalMath20261110.OccurrenceHistory.fresh_not_mem
#print axioms LegalMath20261110.OccurrenceHistory.record_count_once

/-! The independent archived driver already names these dependency targets.
The release driver also names them explicitly so this promotion has its own
subject-bound axiom evidence. Keep this block above all generated surfaces. -/
#print axioms JurisLean.Candidates.FormalTail20261024.u02_3_common_idle_and_zero_coverage_not_support_coverage
#print axioms JurisLean.Candidates.FormalTail20261024.u02_3_finite_enumeration_not_generator_support_coverage
#print axioms JurisLean.Candidates.FormalTail20261024.u03_1_computed_sound_not_dag_connected_to_executable_closure
#print axioms JurisLean.Candidates.FormalTail20261024.u03_1_relative_soundness_not_provenance_dag_to_finite_closure
#print axioms JurisLean.Candidates.FormalTail20261024.u03_1_robust_countermodel_not_connected_to_finite_closure
#print axioms JurisLean.Candidates.FormalTail20261024.u03_2_checked_closure_complete_not_list_carrier_bound
#print axioms JurisLean.Candidates.FormalTail20261024.u03_2_incomplete_fuel_not_carrier_fuel_bound
#print axioms JurisLean.Candidates.FormalTail20261024.u03_2_relative_completeness_not_verified_fuel_bound
#print axioms JurisLean.Candidates.FormalTail20261024.u04_3_arbitrarily_small_not_intercept_coordinate_solved
#print axioms JurisLean.Candidates.FormalTail20261024.u04_3_unpenalized_improves_not_uniqueness
#print axioms JurisLean.Candidates.FormalTail20261024.u04_3_unpenalized_positive_not_penalized_minimizer_existence
#print axioms JurisLean.Candidates.FormalTail20261024.u05_2_bernoulli_brier_not_conditional_expectation_decomposition
#print axioms JurisLean.Candidates.FormalTail20261024.u05_2_selected_risk_not_simultaneous_threshold_or_rare_group
#print axioms JurisLean.Candidates.FormalTail20261024.u06_3_decision_respects_allowed_not_general_uncertainty_comparison
#print axioms JurisLean.Candidates.FormalTail20261024.u06_3_eval_exists_unique_not_interval_multiplication_enclosure
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_decreasing_threshold_at_least_one_includes
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_decreasing_threshold_below_zero_excludes
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_decreasing_unit_interval_at_least_one_is_full
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_decreasing_unit_interval_below_zero_is_empty
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_increasing_threshold_above_one_excludes
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_increasing_threshold_at_most_zero_includes
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_increasing_unit_interval_above_one_is_empty
#print axioms JurisLean.Candidates.FormalTail20261024.u06_4_increasing_unit_interval_at_most_zero_is_full
#print axioms JurisLean.Candidates.FormalTail20261024.u07_1_encode_nonsurjective_not_full_decode_acceptance
#print axioms JurisLean.Candidates.FormalTail20261024.u07_1_retraction_not_full_observation_decoding_acceptance
#print axioms JurisLean.Candidates.FormalTail20261024.u07_1_separation_monotone_not_history_decoding
#print axioms JurisLean.Candidates.FormalTail20261024.u07_2_common_fiber_not_semantic_compatibility
#print axioms JurisLean.Candidates.FormalTail20261024.u07_2_incompatible_fiber_not_layer_compatibility
#print axioms JurisLean.Candidates.FormalTail20261024.u08_1_late_append_uses_selection_stable
#print axioms JurisLean.Candidates.FormalTail20261024.u08_1_late_record_disguised_as_then_known_changes_applicability
#print axioms JurisLean.Candidates.FormalTail20261024.u08_1_mutable_current_status_disagrees_with_cutoff
#print axioms JurisLean.Candidates.FormalTail20261024.u08_1_recorded_after_cutoff_not_visible
#print axioms JurisLean.Candidates.FormalTail20261024.u08_2_current_singleton_does_not_exhaust_reachable
#print axioms JurisLean.Candidates.FormalTail20261024.u08_2_nonempty_observation_preserves_chosen_answer
#print axioms JurisLean.Candidates.FormalTail20261024.u08_3_four_states_do_not_exhaust_dependency_policies
#print axioms JurisLean.Candidates.FormalTail20261024.u08_3_judgment_not_compatibility_world_classification
#print axioms JurisLean.Candidates.FormalTail20261024.u08_3_opposition_preserves_support_not_full_reflection
#print axioms JurisLean.Candidates.FormalTail20261024.u09_1_at_most_once_not_product_protocol_refinement
#print axioms JurisLean.Candidates.FormalTail20261024.u09_1_conservation_not_receipt_revision_order
#print axioms JurisLean.Candidates.FormalTail20261024.u09_1_receipt_coherent_not_cash_uniqueness
#print axioms JurisLean.Candidates.FormalTail20261024.u09_3_greedy_prefix_misses_second_claim
#print axioms JurisLean.Candidates.FormalTail20261024.u09_3_same_institution_accrual_is_not_cash_effect
#print axioms JurisLean.Candidates.FormalTail20261024.u10_2_executor_and_trace_not_full_mixed_operation_coverage
#print axioms JurisLean.Candidates.FormalTail20261024.u10_2_post_invariant_not_gamma_frame_or_service_refinement
#print axioms JurisLean.Candidates.FormalTail20261024.u10_3_business_observation_faithful
#print axioms JurisLean.Candidates.FormalTail20261024.u10_3_one_real_step_zero_abstract_is_not_progress
#print axioms JurisLean.Candidates.FormalTail20261024.u10_3_zero_observation_is_not_progress
#print axioms JurisLean.Candidates.FormalTail20261024.u10_3_zero_step_prohibits_strict_progress
#print axioms JurisLean.Candidates.FormalTail20261024.u10_3_zero_step_ranked_path_is_identity
#print axioms JurisLean.Candidates.FormalTail20261024.u12_2_cubic_reaches_zero_but_expands
#print axioms JurisLean.Candidates.FormalTail20261024.u12_2_halving_damps_toward_zero
#print axioms JurisLean.Candidates.FormalTail20261024.u12_2_negation_orbit_oscillates
#print axioms JurisLean.Candidates.FormalTail20261024.u12_2_one_minus_theta_oscillates
#print axioms JurisLean.Candidates.FormalTail20261024.u12_2_shift_has_no_fixed_point
#print axioms JurisLean.Candidates.FormalTail20261024.u13_1_lawful_stat_input_change_changes_estimate
#print axioms JurisLean.Candidates.FormalTail20261024.u13_1_personal_update_preserves_rule_service
#print axioms JurisLean.Candidates.FormalTail20261024.u13_2_condition_does_not_train_not_persistent_storage_refinement
#print axioms JurisLean.Candidates.FormalTail20261024.u13_2_frames_do_not_imply_authorized_rule_load
#print axioms JurisLean.Candidates.FormalTail20261024.u14_2_common_cause_copy_exceeds_independent_variance
#print axioms JurisLean.Candidates.FormalTail20261024.u14_2_endogenous_equal_sizes_are_not_the_fixed_witness
#print axioms JurisLean.Candidates.FormalTail20261024.u14_2_zero_N_rejects_positive_hypothesis
#print axioms JurisLean.Candidates.FormalTail20261024.u15_1_finite_state_strict_improve_length_bound
#print axioms JurisLean.Candidates.FormalTail20261024.u15_1_no_parameter_successor_has_no_fixed_point
#print axioms JurisLean.Candidates.FormalTail20261024.u15_1_telescoping_consumes_cumulative_improvement
#print axioms JurisLean.Candidates.FormalTail20261024.u15_2_finite_obs_agree_not_global
#print axioms JurisLean.Candidates.FormalTail20261024.u15_2_full_agreement_preserves_risk
#print axioms JurisLean.Candidates.FormalTail20261024.u15_2_key_point_regression_changes_exact_risk
#print axioms JurisLean.Candidates.FormalTail20261024.u15_3_second_round_consumer_is_not_evidence_ladder
#print axioms JurisLean.Candidates.FormalTail20261024.u15_3_two_point_risks_do_not_complete_five_evidence_levels

/-! Generated probability / expectation audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms JurisLean.BusinessRoot.CU_expectation_conservation
#print axioms JurisLean.BusinessRoot.cres_false_eq
#print axioms JurisLean.BusinessRoot.cres_true_eq
#print axioms JurisLean.BusinessRoot.eventMass_twoBranch
#print axioms JurisLean.BusinessRoot.interval_point_not_in_grid
#print axioms JurisLean.BusinessRoot.main_eligible
#print axioms JurisLean.BusinessRoot.main_interval
#print axioms JurisLean.BusinessRoot.main_principal_expectation
#print axioms JurisLean.BusinessRoot.main_threshold_event
#print axioms JurisLean.BusinessRoot.overpay_overpay_expectation
#print axioms JurisLean.BusinessRoot.overpay_principal_expectation
#print axioms JurisLean.BusinessRoot.overpay_raw_expectation
#print axioms JurisLean.BusinessRoot.split_identity
#print axioms JurisLean.BusinessRoot.threshold_zero_distinction
#print axioms JurisLean.BusinessRoot.weighted_congr
#print axioms JurisLean.BusinessRoot.weighted_sub
#print axioms JurisLean.BusinessRoot.weighted_twoBranch
#print axioms JurisLean.FullMath.Probability.Gamma_add_nat
#print axioms JurisLean.FullMath.Probability.betaCDF_one
#print axioms JurisLean.FullMath.Probability.betaCDF_zero
#print axioms JurisLean.FullMath.Probability.beta_mass_total_one
#print axioms JurisLean.FullMath.Probability.beta_mixture_mass
#print axioms JurisLean.FullMath.Probability.beta_ratio
#print axioms JurisLean.FullMath.Probability.brier_excess_identity
#print axioms JurisLean.FullMath.Probability.brier_excess_zero_iff
#print axioms JurisLean.FullMath.Probability.cantelli_core
#print axioms JurisLean.FullMath.Probability.condition_incompatible_iff
#print axioms JurisLean.FullMath.Probability.contaminate_bound
#print axioms JurisLean.FullMath.Probability.contaminate_condition_do_not_commute
#print axioms JurisLean.FullMath.Probability.contamination_bounds
#print axioms JurisLean.FullMath.Probability.dedupAux_cons_fresh
#print axioms JurisLean.FullMath.Probability.dedupAux_cons_seen
#print axioms JurisLean.FullMath.Probability.dedupAux_k_insensitive
#print axioms JurisLean.FullMath.Probability.dedup_conflict_not_overwrite
#print axioms JurisLean.FullMath.Probability.dedup_no_double_update
#print axioms JurisLean.FullMath.Probability.dirWeights_nonneg
#print axioms JurisLean.FullMath.Probability.dirWeights_normalizes
#print axioms JurisLean.FullMath.Probability.dirWeights_update_compose
#print axioms JurisLean.FullMath.Probability.e01_insufficient_escalates
#print axioms JurisLean.FullMath.Probability.e01_within_iff
#print axioms JurisLean.FullMath.Probability.elim_swap_adjacent
#print axioms JurisLean.FullMath.Probability.exclusion_no_langer
#print axioms JurisLean.FullMath.Probability.exclusion_no_langer_top
#print axioms JurisLean.FullMath.Probability.hyperWeights_normalizes
#print axioms JurisLean.FullMath.Probability.hyper_data_changes_posterior
#print axioms JurisLean.FullMath.Probability.illegal_row_in_no_part
#print axioms JurisLean.FullMath.Probability.isolated_no_shared_cluster
#print axioms JurisLean.FullMath.Probability.isolated_symm
#print axioms JurisLean.FullMath.Probability.joint_nonneg
#print axioms JurisLean.FullMath.Probability.joint_normalizes
#print axioms JurisLean.FullMath.Probability.mixture_update_normalizes
#print axioms JurisLean.FullMath.Probability.mixture_update_still_bracketed
#print axioms JurisLean.FullMath.Probability.mixture_within_retained
#print axioms JurisLean.FullMath.Probability.no_cluster_cross
#print axioms JurisLean.FullMath.Probability.part_target_preserved
#print axioms JurisLean.FullMath.Probability.parts_cover
#print axioms JurisLean.FullMath.Probability.pavGo_succ_cons
#print axioms JurisLean.FullMath.Probability.pavGo_weight_sum
#print axioms JurisLean.FullMath.Probability.pav_two_point_optimal
#print axioms JurisLean.FullMath.Probability.posterior_nonneg
#print axioms JurisLean.FullMath.Probability.posterior_normalizes
#print axioms JurisLean.FullMath.Probability.prodAt_append
#print axioms JurisLean.FullMath.Probability.rising_succ
#print axioms JurisLean.FullMath.Probability.sum_out_distrib
#print axioms JurisLean.FullMath.Probability.time_order_enforced
#print axioms JurisLean.FullMath.Probability.unprocessed_mass_bounds
#print axioms JurisLean.FullMath.Probability.unprocessed_mass_degenerate
#print axioms JurisLean.FullMath.Probability.upd_eq_exclSeen
#print axioms JurisLean.FullMath.Probability.upd_self
#print axioms JurisLean.FullMath.Probability.upd_swap

/-! Generated mandate-layer audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms JurisLean.Mandate.CaseIsomorphism.allSelfRelated_of_iso
#print axioms JurisLean.Mandate.CaseIsomorphism.bool_beq_true
#print axioms JurisLean.Mandate.CaseIsomorphism.exists_bijective_inverse
#print axioms JurisLean.Mandate.CaseIsomorphism.isoRel3_allLoops_noRelation
#print axioms JurisLean.Mandate.CaseIsomorphism.isoRel3_allLoops_self
#print axioms JurisLean.Mandate.CaseIsomorphism.isoRel3_iff
#print axioms JurisLean.Mandate.CaseIsomorphism.iso_refl
#print axioms JurisLean.Mandate.CaseIsomorphism.iso_symm
#print axioms JurisLean.Mandate.CaseIsomorphism.iso_trans
#print axioms JurisLean.Mandate.CaseIsomorphism.iso_twoEmpty_swap
#print axioms JurisLean.Mandate.CaseIsomorphism.noRelation_ne_allLoops
#print axioms JurisLean.Mandate.CaseIsomorphism.not_Rel3Iso_allLoops_noRelation
#print axioms JurisLean.Mandate.CaseIsomorphism.not_iso_looped_edgeless
#print axioms JurisLean.Mandate.CaseIsomorphism.pairs3_all_mem
#print axioms JurisLean.Mandate.CaseIsomorphism.preservesR_iff
#print axioms JurisLean.Mandate.CaseIsomorphism.rel3Iso_allLoops_symm_self
#print axioms JurisLean.Mandate.CaseIsomorphism.rel3Iso_iff_by_list
#print axioms JurisLean.Mandate.CaseIsomorphism.rel3Iso_of_preserves
#print axioms JurisLean.Mandate.CaseIsomorphism.swap2_bijective
#print axioms JurisLean.Mandate.CaseIsomorphism.swap2_moves_a_slot
#print axioms JurisLean.Mandate.CaseIsomorphism.triedRenames_complete
#print axioms JurisLean.Mandate.CohortInterval.high_le_added_success
#print axioms JurisLean.Mandate.CohortInterval.high_num_le_den
#print axioms JurisLean.Mandate.CohortInterval.intervalOf_defined
#print axioms JurisLean.Mandate.CohortInterval.intervalOf_none_without_cohort
#print axioms JurisLean.Mandate.CohortInterval.interval_of_empty_successes_legal
#print axioms JurisLean.Mandate.CohortInterval.low_antitone_in_size
#print axioms JurisLean.Mandate.CohortInterval.low_le_added_success
#print axioms JurisLean.Mandate.CohortInterval.low_le_high
#print axioms JurisLean.Mandate.CohortInterval.low_num_le_den
#print axioms JurisLean.Mandate.CohortInterval.low_num_lt_high_num
#print axioms JurisLean.Mandate.CohortRate.addedFailure_le_rate
#print axioms JurisLean.Mandate.CohortRate.rateOfCohort_defined
#print axioms JurisLean.Mandate.CohortRate.rateOfCohort_none_iff
#print axioms JurisLean.Mandate.CohortRate.rateOfCohort_num_le_den
#print axioms JurisLean.Mandate.CohortRate.rate_le_addedSuccess
#print axioms JurisLean.Mandate.DerivedCertificate.admits_iff
#print axioms JurisLean.Mandate.DerivedCertificate.approx_closed
#print axioms JurisLean.Mandate.DerivedCertificate.approx_damped
#print axioms JurisLean.Mandate.DerivedCertificate.approx_error_eq_computedBound
#print axioms JurisLean.Mandate.DerivedCertificate.approx_zero
#print axioms JurisLean.Mandate.DerivedCertificate.certificate_bound_is_computed
#print axioms JurisLean.Mandate.DerivedCertificate.not_admits_negative
#print axioms JurisLean.Mandate.DerivedCertificate.pow_damped
#print axioms JurisLean.Mandate.DerivedCertificate.pow_nonneg_of_nonneg
#print axioms JurisLean.Mandate.Disclosure.compliant_concrete
#print axioms JurisLean.Mandate.Disclosure.compliant_true_iff_covers
#print axioms JurisLean.Mandate.Disclosure.covers_nil_recorded
#print axioms JurisLean.Mandate.Disclosure.not_covers_empty_registry
#print axioms JurisLean.Mandate.Disclosure.occurs_append
#print axioms JurisLean.Mandate.Disclosure.occurs_head
#print axioms JurisLean.Mandate.Disclosure.occurs_monotone
#print axioms JurisLean.Mandate.GameTree.leaves_leaf
#print axioms JurisLean.Mandate.GameTree.leaves_node
#print axioms JurisLean.Mandate.GameTree.value_attains
#print axioms JurisLean.Mandate.GameTree.value_ge_of_mem
#print axioms JurisLean.Mandate.GameTree.value_ignores_payoff_renaming_when_dominated
#print axioms JurisLean.Mandate.GameTree.value_le_value_left
#print axioms JurisLean.Mandate.GameTree.value_le_value_ofList_cons
#print axioms JurisLean.Mandate.GameTree.value_le_value_right
#print axioms JurisLean.Mandate.GameTree.value_leaf
#print axioms JurisLean.Mandate.GameTree.value_node
#print axioms JurisLean.Mandate.GameTree.value_ofList_append_le
#print axioms JurisLean.Mandate.GameTree.value_ofList_concrete
#print axioms JurisLean.Mandate.GameTree.value_ofList_cons
#print axioms JurisLean.Mandate.GameTree.value_ofList_nil
#print axioms JurisLean.Mandate.GameTree.value_ofList_singleton
#print axioms JurisLean.Mandate.GateTable.gate_coverage_total
#print axioms JurisLean.Mandate.GateTable.gate_exists_unique
#print axioms JurisLean.Mandate.GateTable.gate_iff_table
#print axioms JurisLean.Mandate.GateTable.gate_ne_true_of_ne
#print axioms JurisLean.Mandate.GateTable.gate_table_no_duplicates
#print axioms JurisLean.Mandate.GateTable.gates_pairwise_distinct
#print axioms JurisLean.Mandate.Kernel.best_le_best_append
#print axioms JurisLean.Mandate.Kernel.le_max_l
#print axioms JurisLean.Mandate.Kernel.le_max_r
#print axioms JurisLean.Mandate.Kernel.max_zero
#print axioms JurisLean.Mandate.Kernel.rate_le_self
#print axioms JurisLean.Mandate.Kernel.rate_num_le_den
#print axioms JurisLean.Mandate.Kernel.sig3_edges_le_sum
#print axioms JurisLean.Mandate.Kernel.sig3_fst_le_sum
#print axioms JurisLean.Mandate.Kernel.sig3_relabel_edges
#print axioms JurisLean.Mandate.Kernel.sig3_relabel_fst
#print axioms JurisLean.Mandate.Kernel.sig3_relabel_snd
#print axioms JurisLean.Mandate.Kernel.sig3_sum
#print axioms JurisLean.Mandate.Kernel.successes_le_length
#print axioms JurisLean.Mandate.LinearScorer.not_predicts_of_neg
#print axioms JurisLean.Mandate.LinearScorer.predicts_scaled_positive
#print axioms JurisLean.Mandate.LinearScorer.predicts_true_of_nonneg
#print axioms JurisLean.Mandate.LinearScorer.score_cons
#print axioms JurisLean.Mandate.LinearScorer.score_nil_features
#print axioms JurisLean.Mandate.LinearScorer.score_nil_weights
#print axioms JurisLean.Mandate.LinearScorer.score_nonneg_of_allNonNeg
#print axioms JurisLean.Mandate.LinearScorer.score_not_constant
#print axioms JurisLean.Mandate.LinearScorer.score_zero_weights
#print axioms JurisLean.Mandate.MatrixGame.coordination_has_pure_value
#print axioms JurisLean.Mandate.MatrixGame.gap_bounded_by_spread
#print axioms JurisLean.Mandate.MatrixGame.hasPureValue_true_iff
#print axioms JurisLean.Mandate.MatrixGame.lower_le_upper
#print axioms JurisLean.Mandate.MatrixGame.lower_monotone_first
#print axioms JurisLean.Mandate.MatrixGame.pennies_gap_strict
#print axioms JurisLean.Mandate.MatrixGame.pennies_no_pure_value
#print axioms JurisLean.Mandate.MatrixGame.upper_monotone_column
#print axioms JurisLean.Mandate.MixedPennies.agreed_second_moves
#print axioms JurisLean.Mandate.MixedPennies.col_guaranteed
#print axioms JurisLean.Mandate.MixedPennies.four_half
#print axioms JurisLean.Mandate.MixedPennies.mixedNash_uniform
#print axioms JurisLean.Mandate.MixedPennies.no_pure_pair_is_equilibrium
#print axioms JurisLean.Mandate.MixedPennies.payoff_symm
#print axioms JurisLean.Mandate.MixedPennies.row_held
#print axioms JurisLean.Mandate.MixedPennies.two_half
#print axioms JurisLean.Mandate.MixedPennies.u_eq
#print axioms JurisLean.Mandate.MixedPennies.uniform_is_a_mixture
#print axioms JurisLean.Mandate.MixedPennies.value_at_uniform
#print axioms JurisLean.Mandate.OneShotDeviation.atPath_cons_left
#print axioms JurisLean.Mandate.OneShotDeviation.atPath_cons_right
#print axioms JurisLean.Mandate.OneShotDeviation.atPath_cons_terminal
#print axioms JurisLean.Mandate.OneShotDeviation.atPath_nil
#print axioms JurisLean.Mandate.OneShotDeviation.brute_at_root
#print axioms JurisLean.Mandate.OneShotDeviation.brute_cons_left
#print axioms JurisLean.Mandate.OneShotDeviation.brute_cons_right
#print axioms JurisLean.Mandate.OneShotDeviation.deviate_agree_off
#print axioms JurisLean.Mandate.OneShotDeviation.go_bound
#print axioms JurisLean.Mandate.OneShotDeviation.go_exact
#print axioms JurisLean.Mandate.OneShotDeviation.go_terminal
#print axioms JurisLean.Mandate.OneShotDeviation.go_turn_apply
#print axioms JurisLean.Mandate.OneShotDeviation.one_shot_deviation
#print axioms JurisLean.Mandate.OneShotDeviation.one_shot_deviation_le_brute
#print axioms JurisLean.Mandate.OneShotDeviation.outcome_eq_of_le
#print axioms JurisLean.Mandate.OneShotDeviation.outcome_eq_of_not_le
#print axioms JurisLean.Mandate.OneShotDeviation.play_brute
#print axioms JurisLean.Mandate.OneShotDeviation.play_terminal
#print axioms JurisLean.Mandate.OneShotDeviation.play_turn_follows
#print axioms JurisLean.Mandate.OneShotDeviation.tree_brute_root_is_left
#print axioms JurisLean.Mandate.OneShotDeviation.tree_deviation_strictly_worse
#print axioms JurisLean.Mandate.OneShotDeviation.tree_play_brute_actor
#print axioms JurisLean.Mandate.OneShotDeviation.tree_play_brute_second
#print axioms JurisLean.Mandate.OneShotDeviation.tree_play_brute_third
#print axioms JurisLean.Mandate.OneShotDeviation.tree_play_deviation_actor
#print axioms JurisLean.Mandate.PureNash.coordPay_table
#print axioms JurisLean.Mandate.PureNash.coordination_diagonal_is_nash
#print axioms JurisLean.Mandate.PureNash.coordination_label_true
#print axioms JurisLean.Mandate.PureNash.coordination_offdiag_not_nash
#print axioms JurisLean.Mandate.PureNash.isNashPure_fst
#print axioms JurisLean.Mandate.PureNash.isNashPure_of_bestResponses
#print axioms JurisLean.Mandate.PureNash.isNashPure_snd
#print axioms JurisLean.Mandate.PureNash.isNashPure_swap
#print axioms JurisLean.Mandate.PureNash.isNashPure_swap_swap
#print axioms JurisLean.Mandate.PureNash.matchingPennies_no_pure_equilibrium
#print axioms JurisLean.Mandate.PureNash.nashPureExists_false_iff
#print axioms JurisLean.Mandate.PureNash.nashPureExists_swap
#print axioms JurisLean.Mandate.PureNash.nashPureExists_true_iff
#print axioms JurisLean.Mandate.PureNash.nashPure_of_dominant
#print axioms JurisLean.Mandate.PureNash.not_isNashPure_of_col_deviation
#print axioms JurisLean.Mandate.PureNash.not_isNashPure_of_row_deviation
#print axioms JurisLean.Mandate.PureNash.penniesRow_table
#print axioms JurisLean.Mandate.PureNash.pennies_col_dev_00
#print axioms JurisLean.Mandate.PureNash.pennies_col_dev_11
#print axioms JurisLean.Mandate.PureNash.pennies_label_false
#print axioms JurisLean.Mandate.PureNash.pennies_not_nash_00
#print axioms JurisLean.Mandate.PureNash.pennies_not_nash_01
#print axioms JurisLean.Mandate.PureNash.pennies_not_nash_10
#print axioms JurisLean.Mandate.PureNash.pennies_not_nash_11
#print axioms JurisLean.Mandate.PureNash.pennies_row_dev_01
#print axioms JurisLean.Mandate.PureNash.pennies_row_dev_10
#print axioms JurisLean.Mandate.PureNash.pure_labels_discriminate
#print axioms JurisLean.Mandate.ReLUApprox.h1_between
#print axioms JurisLean.Mandate.ReLUApprox.h2_between
#print axioms JurisLean.Mandate.ReLUApprox.lip_eq
#print axioms JurisLean.Mandate.ReLUApprox.lip_pos
#print axioms JurisLean.Mandate.ReLUApprox.out_at_one
#print axioms JurisLean.Mandate.ReLUApprox.out_not_constant
#print axioms JurisLean.Mandate.ReLUApprox.out_origin
#print axioms JurisLean.Mandate.ReLUApprox.out_stable
#print axioms JurisLean.Mandate.ReLUApprox.relu_between
#print axioms JurisLean.Mandate.ReLUFamily.continuous_relu
#print axioms JurisLean.Mandate.ReLUFamily.monotone_relu
#print axioms JurisLean.Mandate.ReLUFamily.relu_approx
#print axioms JurisLean.Mandate.ReLUFamily.relu_classM
#print axioms JurisLean.Mandate.ReLUFamily.relu_dense
#print axioms JurisLean.Mandate.ReLUFamily.relu_dense_iff
#print axioms JurisLean.Mandate.ReLUFamily.relu_neg_one
#print axioms JurisLean.Mandate.ReLUFamily.relu_nonneg
#print axioms JurisLean.Mandate.ReLUFamily.relu_not_constant
#print axioms JurisLean.Mandate.ReLUFamily.relu_not_isAEPolynomial
#print axioms JurisLean.Mandate.ReLUFamily.relu_of_nonneg
#print axioms JurisLean.Mandate.ReLUFamily.relu_of_nonpos
#print axioms JurisLean.Mandate.ReLUFamily.relu_one
#print axioms JurisLean.Mandate.RouteDecision.anyUsable_append
#print axioms JurisLean.Mandate.RouteDecision.excluded_is_skipped
#print axioms JurisLean.Mandate.RouteDecision.firstUsable_cons_notUsable
#print axioms JurisLean.Mandate.RouteDecision.firstUsable_cons_usable
#print axioms JurisLean.Mandate.RouteDecision.firstUsable_nil
#print axioms JurisLean.Mandate.RouteDecision.inactive_is_skipped
#print axioms JurisLean.Mandate.RouteDecision.priority_order_decides
#print axioms JurisLean.Mandate.RouteDecision.some_of_anyUsable_true
#print axioms JurisLean.Mandate.RouteDecision.usable_is_found
#print axioms JurisLean.Mandate.RouteDecision.usable_of_firstUsable_some
#print axioms JurisLean.Mandate.SequentialGames.actor_gets_her_best
#print axioms JurisLean.Mandate.SequentialGames.choose_apply
#print axioms JurisLean.Mandate.SequentialGames.non_actor_may_be_sacrificed
#print axioms JurisLean.Mandate.SequentialGames.outcome_terminal
#print axioms JurisLean.Mandate.SequentialGames.outcome_turn_apply
#print axioms JurisLean.Mandate.SequentialGames.turn_ge_left
#print axioms JurisLean.Mandate.SequentialGames.turn_ge_right
#print axioms JurisLean.Mandate.SequentialGames.turn_monotone
#print axioms JurisLean.Mandate.SequentialGames.two_player_take_better
#print axioms JurisLean.Mandate.SourceRank.grade_binding_iff
#print axioms JurisLean.Mandate.SourceRank.grade_classes_inhabited
#print axioms JurisLean.Mandate.SourceRank.grade_exhaustive
#print axioms JurisLean.Mandate.SourceRank.grade_referenceOnly_iff
#print axioms JurisLean.Mandate.SourceRank.grade_shallRefer_iff
#print axioms JurisLean.Mandate.SourceRank.grade_single_valued
#print axioms JurisLean.Mandate.SourceRank.soft_law_never_binding
#print axioms JurisLean.Mandate.StructureInvariants.discrimination_survives_sum
#print axioms JurisLean.Mandate.StructureInvariants.relabel_cannot_bridge
#print axioms JurisLean.Mandate.StructureInvariants.same_labels
#print axioms JurisLean.Mandate.StructureInvariants.sig3_double
#print axioms JurisLean.Mandate.StructureInvariants.sig3_le_sum_any
#print axioms JurisLean.Mandate.StructureInvariants.signatures_differ
#print axioms JurisLean.Mandate.StructureInvariants.sum_signature_third
#print axioms JurisLean.Mandate.SubstrAdmission.isPrefix_false_of_longer
#print axioms JurisLean.Mandate.SubstrAdmission.isPrefix_refl
#print axioms JurisLean.Mandate.SubstrAdmission.isSubstr_nil_pat
#print axioms JurisLean.Mandate.SubstrAdmission.isSubstr_of_isPrefix
#print axioms JurisLean.Mandate.SubstrAdmission.isSubstr_self
#print axioms JurisLean.Mandate.SubstrAdmission.prefix_adequate_for_admission
#print axioms JurisLean.Mandate.SubstrAdmission.substr_strictly_weaker
#print axioms JurisLean.Mandate.TaxSlices.remainingOf_exhausted
#print axioms JurisLean.Mandate.TaxSlices.remainingOf_le_start
#print axioms JurisLean.Mandate.TaxSlices.taxOf_append
#print axioms JurisLean.Mandate.TaxSlices.taxOf_capped
#print axioms JurisLean.Mandate.TaxSlices.taxOf_empty_table
#print axioms JurisLean.Mandate.TaxSlices.taxOf_prefix_le
#print axioms JurisLean.Mandate.TaxSlices.taxOf_single
#print axioms JurisLean.Mandate.TaxSlices.taxOf_two_brackets
#print axioms JurisLean.Mandate.TaxSlices.taxOf_zero_base
#print axioms JurisLean.Mandate.Waterfall.allocate_concrete
#print axioms JurisLean.Mandate.Waterfall.allocate_concrete_overshoot
#print axioms JurisLean.Mandate.Waterfall.allocate_concrete_remainder
#print axioms JurisLean.Mandate.Waterfall.allocate_cons
#print axioms JurisLean.Mandate.Waterfall.allocate_no_debts
#print axioms JurisLean.Mandate.Waterfall.allocate_not_constant
#print axioms JurisLean.Mandate.Waterfall.conservation
#print axioms JurisLean.Mandate.Waterfall.paidOut_cons
#print axioms JurisLean.Mandate.Waterfall.paidOut_le_payment
#print axioms JurisLean.Mandate.Waterfall.paidOut_nil
#print axioms JurisLean.Mandate.ZeroSumSion.bestResponse_left_forall
#print axioms JurisLean.Mandate.ZeroSumSion.bestResponse_right_forall
#print axioms JurisLean.Mandate.ZeroSumSion.combo_nonneg
#print axioms JurisLean.Mandate.ZeroSumSion.exists_bestResponse_left
#print axioms JurisLean.Mandate.ZeroSumSion.exists_bestResponse_right
#print axioms JurisLean.Mandate.ZeroSumSion.exists_saddlePoint
#print axioms JurisLean.Mandate.ZeroSumSion.lsc_payoff_left
#print axioms JurisLean.Mandate.ZeroSumSion.mixLeft_convex
#print axioms JurisLean.Mandate.ZeroSumSion.mixLeft_isCompact
#print axioms JurisLean.Mandate.ZeroSumSion.mixLeft_nonempty
#print axioms JurisLean.Mandate.ZeroSumSion.mixRight_convex
#print axioms JurisLean.Mandate.ZeroSumSion.mixRight_isCompact
#print axioms JurisLean.Mandate.ZeroSumSion.mixRight_nonempty
#print axioms JurisLean.Mandate.ZeroSumSion.payoff_comb_left
#print axioms JurisLean.Mandate.ZeroSumSion.payoff_comb_right
#print axioms JurisLean.Mandate.ZeroSumSion.quasiconcaveOn_payoff_right
#print axioms JurisLean.Mandate.ZeroSumSion.quasiconvexOn_payoff_left
#print axioms JurisLean.Mandate.ZeroSumSion.usc_payoff_right
#print axioms JurisLean.Mandate.ZeroSumValue.bddAbove_payoff_left
#print axioms JurisLean.Mandate.ZeroSumValue.bddAbove_payoff_right
#print axioms JurisLean.Mandate.ZeroSumValue.bddBelow_payoff_left
#print axioms JurisLean.Mandate.ZeroSumValue.bddBelow_payoff_right
#print axioms JurisLean.Mandate.ZeroSumValue.ciInf_payoff_col_eq
#print axioms JurisLean.Mandate.ZeroSumValue.ciSup_payoff_row_eq
#print axioms JurisLean.Mandate.ZeroSumValue.continuous_payoff_left
#print axioms JurisLean.Mandate.ZeroSumValue.continuous_payoff_right
#print axioms JurisLean.Mandate.ZeroSumValue.exists_value
#print axioms JurisLean.Mandate.ZeroSumValue.lowerValue_eq_payoff
#print axioms JurisLean.Mandate.ZeroSumValue.lowerValue_le_upperValue
#print axioms JurisLean.Mandate.ZeroSumValue.upperValue_eq_payoff
#print axioms JurisLean.Mandate.ZeroSumValue.upperValue_le_lowerValue
#print axioms JurisLean.Mandate.ZeroSumValue.value_eq
#print axioms JurisLean.Mandate.ZeroSumValue.weakDuality

/-! Generated remaining-closure audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms JurisLean.Candidates.FormalTail20261024.half_pow_pos
#print axioms JurisLean.Candidates.FormalTail20261024.half_pow_shrinks
#print axioms JurisLean.Candidates.FormalTail20261024.halve_iterate_one
#print axioms JurisLean.Candidates.FormalTail20261024.negate_iterate_even
#print axioms JurisLean.Candidates.FormalTail20261024.negate_iterate_odd
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.Actual.admitted_closure_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.Actual.current_admitted_seed
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.Actual.current_law
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.Actual.current_method
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.Actual.current_nonempty
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.Actual.current_rule_valid
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.explicit_negative_iff
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.finite_closure_same_cn_world
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.missing_support_is_not_negation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.must_facts_strict_counterexample
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.provenance_same_cn_world
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.CompilerBridge.signed_refines
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.actual_head_is_found
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.bargain_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.behavior_actual_selected
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.behavior_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.cash_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.causal_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.exact_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.fit_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.fit_to_private_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.probability_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.retained_call
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.rsi_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Engines.rsi_loaded_report_table
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.acquisition_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.actual_institution_frame
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.actual_kernel_projection
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.actual_retained_report
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.agency_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.bankruptcy_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.common_model_realization
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.compensation_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.complete_replay
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.connected
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.evidence_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.failure_exits_continue
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.following_policy_reads_actual_post
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.interpretation_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.jurisdiction_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.lifecycle_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.measurable_reading
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.offense_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.old_evidence_preserved
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.proposal_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.resJudicata_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.InstitutionalContinuation.rights_continuation
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.acquisition_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.agency_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.bankruptcy_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.compensation_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.evidence_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.formation_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.interpretation_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.jurisdiction_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.lifecycle_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.offense_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.proposal_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.resJudicata_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Institutions.rights_feedback
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.LegalReady.fit
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.actual_cash_payoff
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.actual_episode
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.actual_native_choice
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.actual_reachable_learning_changes_choice
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.actual_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.amount_nonnegative
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.calibrated_actual_table
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.chosen_maximizes_actual_cash
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.complete_source_path_projection
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.complete_source_prefix_projection
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.episode_events
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.episode_read
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.episode_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.episode_replay
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.event_present
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.expected_actual_cash
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.expected_amount
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.full_history_decoded
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.full_replay
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.learning_changes_actual_choice
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.measurable_projection
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.native_choice_maximizes_actual_expected_cash
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.native_source
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.next_choice_reads_loaded_table
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.paired_performance
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.post_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.post_world
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.projection_append
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.public_performance
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.raw_performance
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.realizedPayoff_eq_amount
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.run_append
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.run_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.score_formula
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.score_from_same_xi
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.source_kernel_projection
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.source_private_is_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.source_response_from_same_xi
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.Menu.source_update_commutes
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.actualWorld_facts
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.actual_payment
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.actual_permission
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.admitted_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.cashPost_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.cashPost_world_check
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.cash_source_known
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.current_admitted_view
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.episode_keeps_events
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.episode_read
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.episode_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.episode_replay
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.every_finite_prefix
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fitPost_cell
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fitPost_formula
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fitPost_norm
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fitReady_of_modelReady
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fit_fresh_admit
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fit_fresh_learn
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fitted_numeric_projection
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fitted_original_after
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.freshId_not_mem
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.fresh_request
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.initial_read
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.initial_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_events
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_formula
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_ledger
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_legal_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_modelReady
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_payment_event
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_read
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.learned_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.native_fit_output
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.new_cash_not_event
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.new_cash_not_ledger
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.new_material_absent
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.new_material_filter_empty
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.new_material_not_key
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.new_material_not_registered
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.performPaired_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.performPayment_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.performance_agreement
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.performance_assessed
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.performance_selected_rule
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.performance_selected_template
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.physical_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.preparation_replay
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.prepared_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.prepared_allowed
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.prepared_lookup
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.recorded_actual
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.run_read
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.run_ready
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.source_admitted
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.Numeric.world_check
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.actual_learning_frame
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.actual_legal_step_worlds
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.actual_post_commutes
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.actual_step_law
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.actual_step_lintegral
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.encode_injective
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.finite_sequence_catalog
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.learnReport_entity_frame
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.learn_retained_actual_table
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.legal_entity_feedback_law
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.measurable_joint_legal_readout
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.next_action_reads_actual_post
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.readout_kernel_transport
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.replay_append
#print axioms LegalMath.RemainingClosure.CNSemanticConnection.representedReply_eq
#print axioms LegalMath.RemainingClosure.CouplingLift.actual_feedback_lift
#print axioms LegalMath.RemainingClosure.CouplingLift.contraction_of_point_coupling
#print axioms LegalMath.RemainingClosure.CouplingLift.lifted_map
#print axioms LegalMath.RemainingClosure.CouplingLift.primal_eq_iInf
#print axioms LegalMath.RemainingClosure.EntitySemantics.Actual.actual_proof_and_world_agree
#print axioms LegalMath.RemainingClosure.EntitySemantics.Actual.actual_stored_decision_formula
#print axioms LegalMath.RemainingClosure.EntitySemantics.Actual.bare_query_counterexample
#print axioms LegalMath.RemainingClosure.EntitySemantics.Actual.compound_institution_same_question
#print axioms LegalMath.RemainingClosure.EntitySemantics.Actual.query_is_coherent
#print axioms LegalMath.RemainingClosure.EntitySemantics.Actual.same_scope_is_not_same_question
#print axioms LegalMath.RemainingClosure.EntitySemantics.actual_formula_checker_assessment
#print axioms LegalMath.RemainingClosure.EntitySemantics.actual_judgment_refines_same_world
#print axioms LegalMath.RemainingClosure.EntitySemantics.correctness_uses_same_assessment
#print axioms LegalMath.RemainingClosure.EntitySemantics.determinate_assessment_eq
#print axioms LegalMath.RemainingClosure.EntitySemantics.formula_entity_feedback_law
#print axioms LegalMath.RemainingClosure.EntitySemantics.formula_learnReport_legal_readouts
#print axioms LegalMath.RemainingClosure.EntitySemantics.learnReport_legal_readouts
#print axioms LegalMath.RemainingClosure.EntitySemantics.learnReport_preserves_coherent_query
#print axioms LegalMath.RemainingClosure.EntitySemantics.matched_decision_has_same_source
#print axioms LegalMath.RemainingClosure.EntitySemantics.private_table_preserves_coherence
#print axioms LegalMath.RemainingClosure.EntitySemantics.proofAt_known_assessment
#print axioms LegalMath.RemainingClosure.EntitySemantics.selected_formula_refines_supported_world
#print axioms LegalMath.RemainingClosure.EntitySemantics.selected_law_is_actual
#print axioms LegalMath.RemainingClosure.EntitySemantics.selected_method_is_actual
#print axioms LegalMath.RemainingClosure.FullEventLog.Business.complete_business_log_conservation
#print axioms LegalMath.RemainingClosure.FullEventLog.Business.copied_payment_record_counts_once
#print axioms LegalMath.RemainingClosure.FullEventLog.Business.measurements_not_collapsed
#print axioms LegalMath.RemainingClosure.FullEventLog.Business.u00_event_identity
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.commands_injective
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.commands_runHistory
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.commands_runHistoryFrom
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.complete_history_all_readouts
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.complete_history_roundtrip
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.decodeGlobal_encodeGlobal
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.encodeGlobal_decodeGlobal
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.encodeGlobal_injective
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.new_occurrence_adds_one
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.occurrence_replay_preserves_events
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.record_only_counterexample
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.record_only_physical_event_count
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.replay_commands
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.runHistoryFrom_snoc
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.runHistory_commands
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.token_history_roundtrip
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.zero_step_keeps_initial
#print axioms LegalMath.RemainingClosure.FullEventLog.CN.zero_step_roots_distinct
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.decode_encode
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.encodeFrom_wellFormed
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.encode_append
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.encode_decode
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.encode_injective
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.encode_length
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.encode_wellFormed
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.every_readout_preserved
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.forget_append
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.forget_encodeFrom
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.fresh_operation_step
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.general_reports_need_not_be_single_valued
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.reports_pair_roundtrip
#print axioms LegalMath.RemainingClosure.FullEventLog.Tokens.reports_roundtrip
#print axioms LegalMath.RemainingClosure.PolicyIndependentFeedback.learned_policy_law_contraction
#print axioms LegalMath.RemainingClosure.PolicyIndependentFeedback.step_atoms
#print axioms LegalMath.RemainingClosure.PolicyIndependentFeedback.step_independent_of_policy
#print axioms LegalMath.RemainingClosure.PolicyIndependentFeedback.update_same
#print axioms LegalMath.RemainingClosure.UnifiedClosure.actual_projected_law
#print axioms LegalMath.RemainingClosure.UnifiedClosure.actual_source_law_contracts
#print axioms LegalMath.RemainingClosure.W1Atoms.after_distinct
#print axioms LegalMath.RemainingClosure.W1Atoms.all_couplings_are_matrices
#print axioms LegalMath.RemainingClosure.W1Atoms.coupling_four_atoms
#print axioms LegalMath.RemainingClosure.W1Atoms.coupling_probability
#print axioms LegalMath.RemainingClosure.W1Atoms.finite_cost_iInf
#print axioms LegalMath.RemainingClosure.W1Atoms.step_supported_atoms
#print axioms LegalMath.RemainingClosure.W1Atoms.twoAtomIdentification
#print axioms LegalMath.RemainingClosure.W1Invariant.invariant_exists
#print axioms LegalMath.RemainingClosure.W1Invariant.orbit_supported
#print axioms LegalMath.RemainingClosure.W1Invariant.successive_distance
#print axioms LegalMath.RemainingClosure.W1Invariant.successive_integrals
#print axioms LegalMath.RemainingClosure.W1Invariant.test_gap
#print axioms LegalMath.RemainingClosure.W1Invariant.uniqueInvariantLaw
#print axioms LegalMath.RemainingClosure.W1Laws.P_supported
#print axioms LegalMath.RemainingClosure.W1Laws.continuous_P
#print axioms LegalMath.RemainingClosure.W1Laws.continuous_probability
#print axioms LegalMath.RemainingClosure.W1Laws.coupling_probability
#print axioms LegalMath.RemainingClosure.W1Laws.coupling_test_bound
#print axioms LegalMath.RemainingClosure.W1Laws.dist_le_dstar
#print axioms LegalMath.RemainingClosure.W1Laws.distributionW1_le_five
#print axioms LegalMath.RemainingClosure.W1Laws.distributionW1_separates
#print axioms LegalMath.RemainingClosure.W1Laws.distribution_test_bound
#print axioms LegalMath.RemainingClosure.W1Laws.dstar_le_five
#print axioms LegalMath.RemainingClosure.W1Laws.integral_P
#print axioms LegalMath.RemainingClosure.W1Laws.invariant_unique
#print axioms LegalMath.RemainingClosure.W1Laws.lipschitz_dstar_bound
#print axioms LegalMath.RemainingClosure.W1Laws.supportedLaws_compact
#print axioms LegalMath.RemainingClosure.W1Sharp.contraction_constant_sharp
#print axioms LegalMath.RemainingClosure.W1Sharp.left_in_square
#print axioms LegalMath.RemainingClosure.W1Sharp.right_in_square
#print axioms LegalMath.RemainingClosure.W1Sharp.witness_distance
#print axioms LegalMath.RemainingClosure.W1Sharp.witness_matrix_cost
#print axioms LegalMath.RemainingClosure.W1Sharp.witness_primal_cost
#print axioms LegalMath.RemainingClosure.W1Transport.couplingAt_cost
#print axioms LegalMath.RemainingClosure.W1Transport.couplingAt_fst
#print axioms LegalMath.RemainingClosure.W1Transport.couplingAt_mem
#print axioms LegalMath.RemainingClosure.W1Transport.couplingAt_snd
#print axioms LegalMath.RemainingClosure.W1Transport.coupling_supported
#print axioms LegalMath.RemainingClosure.W1Transport.distributionW1_eq_iInf
#print axioms LegalMath.RemainingClosure.W1Transport.distributionW1_le_cost
#print axioms LegalMath.RemainingClosure.W1Transport.generalW1Lift
#print axioms LegalMath.RemainingClosure.W1Transport.measurable_dstar
#print axioms LegalMath.RemainingClosure.W1Transport.transported_cost
#print axioms LegalMath.RemainingClosure.W1Transport.transported_fst
#print axioms LegalMath.RemainingClosure.W1Transport.transported_snd
#print axioms LegalMath.RemainingClosure.W1Transport.weight_nonneg
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.actual_zero_likelihood_is_pending
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.excluded_material_stays_unusable
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.excluded_report_cannot_reenter_learning
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.null_observation_not_identified
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.positive_event_conditioning
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.positive_mass_updates
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.positive_observation_fiber
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.regular_conditional_exists
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.regular_conditional_unique_ae
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.unresolved_evidence_query_keeps_pending
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.zero_mass_keeps_prior
#print axioms LegalMath20261110.RemainingClosure.EvidenceConditioning.zero_mass_normalization_is_not_probability
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.active_interpretation_menu
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.active_robust_business_closed_loop
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.active_robust_glb
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.arbitrary_interpretations_finite_menu
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.best_ge_base
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.best_ge_member
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.best_mem
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.best_value
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.choice_keeps_actual_update
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.common_branch_optimizer
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.compact_interpretation_min_attained
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.criteria_coincide_on_interpretation_independence
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.empty_active_interpretations_exit
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.empty_interpretations_exit
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.empty_menu_exit
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.finite_menu_argmax
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.measurable_active_choice_on_discrete_history
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.measurable_bayes
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.measurable_best
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.measurable_countable_robust
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.measurable_separable_robust
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.minimax_and_expectation_do_not_commute
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.next_choice_reads_actual_post
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.nonmeasurable_winning_region_counterexample
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.open_interval_has_no_maximizer
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.robust_business_closed_loop
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.robust_error_transport
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.robust_le_bayes
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.robust_le_branch
#print axioms LegalMath20261110.RemainingClosure.InterpretationChoice.unbounded_menu_has_named_exit
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.actual_private_policy_is_permitted
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.core_direct_learning_adequacy
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.correlation_is_not_independent_product
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.equal_personal_records_no_leak
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.finite_learning_equilibrium_and_kuhn
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.guardedStep_decreases_rank
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.guardedStep_of_nash
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.guarded_gain_is_real
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.guarded_learning_selection_converges
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.kuhn_preserves_joint_history_learning_payoff
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.learningPolicy_raw
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.menuChoice_permitted
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.menuChoice_support
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.native_step_joint_learning
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.next_decision_uses_actual_personal_update
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.potentialRank_decreases
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.privateParameter_append
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.private_learning_selection_joint_converges
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.private_parameters_advance
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.profitable_move_is_detected
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.same_actual_joint_post
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.simultaneous_best_replies_can_cycle
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.strict_rank_trace
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.two_player_learning_instance
#print axioms LegalMath20261110.RemainingClosure.MultiAgentFeedback.two_player_learning_kuhn
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.compProd_map_semiconjugacy
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.complete_prefix_transport
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.full_event_history_path_transport
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.full_event_history_readout_transport
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.gluePrefix_restrict
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.mapPath_restrict
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.mapPrefix_glue
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.measurable_constantPrefix
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.measurable_gluePrefix
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.measurable_mapPath
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.measurable_mapPrefix
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.pathLaw_transport
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.pathLaw_transport_initial
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.path_measure_ext
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.prefixLaw_succ
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.prefixLaw_zero
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.response_finite_prefix_joint_law
#print axioms LegalMath20261110.RemainingClosure.ProcessTransport.response_full_path_joint_law
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.actual_refresh_keeps_authority_and_history
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.actual_refresh_transports_invariant
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.arbitrary_switching_need_not_converge
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.clock_step_apply
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.clock_step_closed
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.clock_time_iterations
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.clocked_path_invariant
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.commuting_changes_have_unique_attractor
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.current_evaluation_uses_actual_refreshed_environment
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.every_alternating_change_is_strictly_contracting
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.evolve_fixed
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.measurable_clockInvariant
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.nonautonomous_forgetting
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.nonautonomous_markov
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.nonautonomous_path_invariant
#print axioms LegalMath20261110.RemainingClosure.RuleEvolution.old_cutoff_survives_later_refresh
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.actual_arrival_commutes
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.actual_joint_arrival_law
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.actual_joint_arrival_readout_law
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.actual_private_post_is_original_source_step
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.arbitrary_arrival_markov
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.arrival_preserves_actual_business
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.completed_request_leaves_pending_queue
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.next_policy_uses_actual_arrival_post
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.replay_append
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.revision_consumes_actual_corrected_store
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.GeneralArrival.unknown_request_remains_pending
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.actual_negative_requires_closed_window
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.actual_revision_and_refit
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.actual_unclosed_window_is_pending
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.completed_eq_nil
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.completed_feedback_changes_controlled_choice
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.completion_update_eq
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.controlled_next_choice_reads_completed_feedback
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.due_time_exact
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.measurable_learnBatch
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.measurable_numeric
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.measurable_thresholdChoice
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.measurable_visibleTimedHistory
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.no_fabricated_zero_label
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.noncompletion_stays_pending
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.ordered_occurrences_retained
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.pending_continuation_adds_no_observation
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.pending_episode_keeps_learner_when_queue_empty
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.pending_episode_on_original_chain
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.pending_is_needed
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.uncompleted_events_do_not_update
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.variable_delay_markov
#print axioms LegalMath20261110.RemainingClosure.TemporalFeedback.visible_policy_no_leak

/-! Generated seam-wave audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms JurisLean.Seams.AdjudicationBridge.admissible_trialDomain
#print axioms JurisLean.Seams.AdjudicationBridge.argument_undec_not_final_undetermined
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_F_empty
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_admissible
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_attackers_p
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_attackers_q
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_attacks_pair_ne
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_baseConflictFree
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_baseSet
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_finalDefeated_q
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_finalDerivable_p
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_grounded_eq_empty
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_iter_eq_empty
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_not_finalDerivable_q
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_p_ne_q
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_p_not_grounded
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_p_undecided
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_policy_invariant
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_q_not_grounded
#print axioms JurisLean.Seams.AdjudicationBridge.cycle2_q_undecided
#print axioms JurisLean.Seams.AdjudicationBridge.finalDerivable_within_grounded
#print axioms JurisLean.Seams.AdjudicationBridge.gateAdmitsRejectingPolicy
#print axioms JurisLean.Seams.AdjudicationBridge.grounded_equivalence
#print axioms JurisLean.Seams.AdjudicationBridge.grounded_rejection_is_not_legal_refutation
#print axioms JurisLean.Seams.AdjudicationBridge.grounded_support_correspondence
#print axioms JurisLean.Seams.AdjudicationBridge.mem_allowedSet_iff
#print axioms JurisLean.Seams.AdjudicationBridge.mem_attackers
#print axioms JurisLean.Seams.AdjudicationBridge.mem_attackers_of_mem
#print axioms JurisLean.Seams.AdjudicationBridge.mem_baseSet_iff
#print axioms JurisLean.Seams.AdjudicationBridge.mem_rounds_fst_fires
#print axioms JurisLean.Seams.AdjudicationBridge.mem_rounds_succ_fst_iff
#print axioms JurisLean.Seams.AdjudicationBridge.mem_rounds_succ_snd_iff
#print axioms JurisLean.Seams.AdjudicationBridge.mem_stableKernel_iff
#print axioms JurisLean.Seams.AdjudicationBridge.notMemEmptyFinset
#print axioms JurisLean.Seams.AdjudicationBridge.proof_failure_not_ontic_negation
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_fst_mono
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_fst_mono_add
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_fst_subset_args
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_safe
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_snd_attacker
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_snd_mono
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_snd_mono_add
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_snd_subset_args
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_succ_fst
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_succ_snd
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_within_grounded
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_zero_fst
#print axioms JurisLean.Seams.AdjudicationBridge.rounds_zero_snd
#print axioms JurisLean.Seams.AdjudicationBridge.stableKernel_subset
#print axioms JurisLean.Seams.AdjudicationBridge.stableKernel_subset_allowedSet
#print axioms JurisLean.Seams.AdjudicationBridge.stable_kernel_singleton_of_allowed_singleton
#print axioms JurisLean.Seams.AdjudicationBridge.subset_allowedSet
#print axioms JurisLean.Seams.AdjudicationBridge.trial_admissible_exists
#print axioms JurisLean.Seams.AdjudicationBridge.trial_admissible_no_blank
#print axioms JurisLean.Seams.AdjudicationBridge.trial_allowedSet
#print axioms JurisLean.Seams.AdjudicationBridge.trial_boundary
#print axioms JurisLean.Seams.AdjudicationBridge.trial_collapse_fails
#print axioms JurisLean.Seams.AdjudicationBridge.trial_stableKernel
#print axioms JurisLean.Seams.AdjudicationBridge.two_valued_exclusion
#print axioms JurisLean.Seams.AdjudicationBridge.unique_verdict_iff_stable_kernel_singletons
#print axioms JurisLean.Seams.AdjudicationBridge.unique_verdict_reverse_unconditional_falsum
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_consensusRank_eq_foldr_max
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_consensusRank_ge_component
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_consensusRank_not_meet_reading
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_consensusRank_rank_mem_bound
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_consensus_rank_not_raised_above_bound
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_foldr_bound_closed
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_meet_foldr_le_head
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_nat_max_bound_closed
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_nat_min_aggregate_not_raised_above_bound
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_nat_min_le_left
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_nat_min_le_right
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_registered_obligation_is_open
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_trustLE_trans
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_trust_aggregate_le_head
#print axioms JurisLean.Seams.BoundaryBridge5.bb5_trust_aggregate_not_raised_above_bound
#print axioms JurisLean.Seams.BoundaryClosure.AdjudicationRewriter.apply_preserves_evaluation
#print axioms JurisLean.Seams.BoundaryClosure.OutcomeMapOp.boundary2_obligations_hand_over
#print axioms JurisLean.Seams.BoundaryClosure.OutcomeMapOp.closure_boundary1_no_failure_upgrade
#print axioms JurisLean.Seams.BoundaryClosure.OutcomeMapOp.closure_boundary1_not_complete
#print axioms JurisLean.Seams.BoundaryClosure.OutcomeMapOp.closure_boundary2_no_partial_laundering
#print axioms JurisLean.Seams.BoundaryClosure.OutcomeMapOp.closure_boundary2_partial_preserved
#print axioms JurisLean.Seams.BoundaryClosure.adjudicate_of_incomplete_evaluation
#print axioms JurisLean.Seams.BoundaryClosure.alwaysClaimsEmpty_is_a_claimer
#print axioms JurisLean.Seams.BoundaryClosure.boundary1_family_excludes_launderer
#print axioms JurisLean.Seams.BoundaryClosure.boundary3_alwaysClaims_outside_family
#print axioms JurisLean.Seams.BoundaryClosure.boundary3_attested_carries_proof
#print axioms JurisLean.Seams.BoundaryClosure.boundary3_general_form_is_false
#print axioms JurisLean.Seams.BoundaryClosure.boundary3_out_of_family_claim_without_proof
#print axioms JurisLean.Seams.BoundaryClosure.boundary4_adverseAdjudication_satisfied
#print axioms JurisLean.Seams.BoundaryClosure.boundary4_general_form_is_false
#print axioms JurisLean.Seams.BoundaryClosure.boundary4_out_of_family_rewriter_reaches_adverse
#print axioms JurisLean.Seams.BoundaryClosure.boundary4_rewriter_outside_family
#print axioms JurisLean.Seams.BoundaryClosure.boundary4_supplyAuthority_branch_inhabited
#print axioms JurisLean.Seams.BoundaryClosure.carriesTaint_iff_exists_tainted_in_inputs
#print axioms JurisLean.Seams.BoundaryClosure.carriesTaint_iff_taintOfInputs_tainted
#print axioms JurisLean.Seams.BoundaryClosure.carriesTaint_of_poolTaint_tainted
#print axioms JurisLean.Seams.BoundaryClosure.carriesTaint_of_taintOfInputs_tainted
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary3_no_unproved_emptiness
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary4_incomplete_not_adverse
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary4_not_pending
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary4_solverIncomplete
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary5_consensus_not_escalating
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary5_trust_not_raised
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary5_trust_proof_le
#print axioms JurisLean.Seams.BoundaryClosure.closure_boundary6_taint_never_cleaned
#print axioms JurisLean.Seams.BoundaryClosure.consensusRank_le_of_le
#print axioms JurisLean.Seams.BoundaryClosure.consensus_cannot_reach_next_rank
#print axioms JurisLean.Seams.BoundaryClosure.delimitation_is_not_general
#print axioms JurisLean.Seams.BoundaryClosure.exists_tainted_in_inputs
#print axioms JurisLean.Seams.BoundaryClosure.incompleteInputFor_evaluation_is_incomplete
#print axioms JurisLean.Seams.BoundaryClosure.joinTaint_assoc
#print axioms JurisLean.Seams.BoundaryClosure.joinTaint_clean_left
#print axioms JurisLean.Seams.BoundaryClosure.joinTaint_clean_right
#print axioms JurisLean.Seams.BoundaryClosure.joinTaint_eq_tainted_iff
#print axioms JurisLean.Seams.BoundaryClosure.joinTaint_idem
#print axioms JurisLean.Seams.BoundaryClosure.joinTaint_tainted_left
#print axioms JurisLean.Seams.BoundaryClosure.poolTaint_eq_taintOfInputs
#print axioms JurisLean.Seams.BoundaryClosure.resubmitTimes_carriesTaint
#print axioms JurisLean.Seams.BoundaryClosure.resubmit_preserves_total_taint
#print axioms JurisLean.Seams.BoundaryClosure.sampleAuthority_consequences_request_bound
#print axioms JurisLean.Seams.BoundaryClosure.sampleAuthority_finding_is_unmet
#print axioms JurisLean.Seams.BoundaryClosure.seamB4Reviewer_isNonempty
#print axioms JurisLean.Seams.BoundaryClosure.stageOutput_taint
#print axioms JurisLean.Seams.BoundaryClosure.taintOfInputs_append
#print axioms JurisLean.Seams.BoundaryClosure.taintOfInputs_cons
#print axioms JurisLean.Seams.BoundaryClosure.taintOfInputs_eq_tainted_iff
#print axioms JurisLean.Seams.BoundaryClosure.taintOfInputs_nil
#print axioms JurisLean.Seams.BoundaryClosure.taintOfInputs_of_carriesTaint
#print axioms JurisLean.Seams.BoundaryClosure.taintOfInputs_snoc
#print axioms JurisLean.Seams.BoundaryClosure.trustLE_refl
#print axioms JurisLean.Seams.BoundaryClosure.trustLE_trans
#print axioms JurisLean.Seams.BoundaryClosure.validatedAuthority_nonempty
#print axioms JurisLean.Seams.BurdenStatutes.admissible_disjointVerdict
#print axioms JurisLean.Seams.BurdenStatutes.admissible_fullInterDomain
#print axioms JurisLean.Seams.BurdenStatutes.art108_and_art109_standards_differ
#print axioms JurisLean.Seams.BurdenStatutes.art108_art109_phrases_are_distinct
#print axioms JurisLean.Seams.BurdenStatutes.art108_finding_does_not_determine_ontic
#print axioms JurisLean.Seams.BurdenStatutes.art108_high_probability_yields_existence
#print axioms JurisLean.Seams.BurdenStatutes.art108_no_gap_nofinding
#print axioms JurisLean.Seams.BurdenStatutes.art108_phrase_is_high_probability_not_paraphrase
#print axioms JurisLean.Seams.BurdenStatutes.art108_unclarity_yields_nonexistence
#print axioms JurisLean.Seams.BurdenStatutes.art109_all_five_use_the_stricter_tier
#print axioms JurisLean.Seams.BurdenStatutes.art109_five_matters_are_enumerated
#print axioms JurisLean.Seams.BurdenStatutes.art109_tier_is_not_the_108_tier
#print axioms JurisLean.Seams.BurdenStatutes.art90_adverse_when_burdened_party_has_gap
#print axioms JurisLean.Seams.BurdenStatutes.art90_not_adverse_for_the_other_party
#print axioms JurisLean.Seams.BurdenStatutes.art91_assigns_has_a_witness
#print axioms JurisLean.Seams.BurdenStatutes.art91_burden_follows_assertion
#print axioms JurisLean.Seams.BurdenStatutes.art91_clause_partition
#print axioms JurisLean.Seams.BurdenStatutes.art91_two_clauses_exhaust_the_four_poles
#print axioms JurisLean.Seams.BurdenStatutes.art92_admission_is_exact_conjunction
#print axioms JurisLean.Seams.BurdenStatutes.art92_confirmation_does_not_determine_ontic
#print axioms JurisLean.Seams.BurdenStatutes.art92_confirmation_gate_follows_consistency
#print axioms JurisLean.Seams.BurdenStatutes.art92_waiver_covers_only_ordinary_class
#print axioms JurisLean.Seams.BurdenStatutes.art93_item_one_is_in_neither_tier
#print axioms JurisLean.Seams.BurdenStatutes.art93_overturn_entry_matches_seam
#print axioms JurisLean.Seams.BurdenStatutes.art93_overturn_is_at_least_as_strong_as_rebut
#print axioms JurisLean.Seams.BurdenStatutes.art93_overturn_tier_covers_items_five_to_seven
#print axioms JurisLean.Seams.BurdenStatutes.art93_rebuttal_and_overturn_tiers_are_not_merged
#print axioms JurisLean.Seams.BurdenStatutes.art93_rebuttal_tier_covers_items_two_to_four
#print axioms JurisLean.Seams.BurdenStatutes.art93_seven_items_are_enumerated
#print axioms JurisLean.Seams.BurdenStatutes.art93_tiers_are_disjoint
#print axioms JurisLean.Seams.BurdenStatutes.disjointVerdict_fails_fullInterClosed
#print axioms JurisLean.Seams.BurdenStatutes.disjointVerdict_fails_part_three
#print axioms JurisLean.Seams.BurdenStatutes.disjointVerdict_holds_part_one
#print axioms JurisLean.Seams.BurdenStatutes.disjointVerdict_holds_part_two
#print axioms JurisLean.Seams.BurdenStatutes.disjointVerdict_is_not_lawful
#print axioms JurisLean.Seams.BurdenStatutes.disjointVerdict_kernel_is_empty
#print axioms JurisLean.Seams.BurdenStatutes.escape_tier_cannot_name_a_nonblank_domain
#print axioms JurisLean.Seams.BurdenStatutes.escape_tier_has_no_gate
#print axioms JurisLean.Seams.BurdenStatutes.exceptional_fact_requires_the_stricter_tier
#print axioms JurisLean.Seams.BurdenStatutes.exceptional_matters_are_five
#print axioms JurisLean.Seams.BurdenStatutes.exempt_items_are_seven
#print axioms JurisLean.Seams.BurdenStatutes.fullInterClosed_implies_weak
#print axioms JurisLean.Seams.BurdenStatutes.fullInterDomain_is_lawful
#print axioms JurisLean.Seams.BurdenStatutes.fullInter_collapse_fails
#print axioms JurisLean.Seams.BurdenStatutes.fullInter_holds_fullInterClosed
#print axioms JurisLean.Seams.BurdenStatutes.fullInter_holds_part_one
#print axioms JurisLean.Seams.BurdenStatutes.fullInter_holds_part_three
#print axioms JurisLean.Seams.BurdenStatutes.fullInter_holds_part_two
#print axioms JurisLean.Seams.BurdenStatutes.fullInter_kernel_is_singleton
#print axioms JurisLean.Seams.BurdenStatutes.lawful_does_not_imply_collapse
#print axioms JurisLean.Seams.BurdenStatutes.lawful_named_standard_is_a_named_tier
#print axioms JurisLean.Seams.BurdenStatutes.lawful_of_allowedSet_singleton
#print axioms JurisLean.Seams.BurdenStatutes.lawful_part_one
#print axioms JurisLean.Seams.BurdenStatutes.lawful_part_three
#print axioms JurisLean.Seams.BurdenStatutes.lawful_part_two
#print axioms JurisLean.Seams.BurdenStatutes.named_tier_exhausts_non_escape
#print axioms JurisLean.Seams.BurdenStatutes.ordinary_fact_gets_the_ordinary_tier
#print axioms JurisLean.Seams.BurdenStatutes.standard109_named_at_implies_collapse
#print axioms JurisLean.Seams.BurdenStatutes.standard_tier_gap_witness
#print axioms JurisLean.Seams.BurdenStatutes.standard_tier_is_a_hierarchy
#print axioms JurisLean.Seams.BurdenStatutes.standard_tier_two_way_decision
#print axioms JurisLean.Seams.BurdenStatutes.standard_tiers_cannot_be_merged
#print axioms JurisLean.Seams.BurdenStatutes.statutory_escape_is_not_a_named_tier
#print axioms JurisLean.Seams.BurdenStatutes.statutory_shift_blocks_art91
#print axioms JurisLean.Seams.BurdenStatutes.statutory_shift_has_a_witness
#print axioms JurisLean.Seams.BurdenStatutes.statutory_shift_needs_a_citation
#print axioms JurisLean.Seams.BurdenStatutes.stricter_tier_requires_a_classified_fact
#print axioms JurisLean.Seams.BurdenStatutes.the_bridge_respects_the_109_table
#print axioms JurisLean.Seams.BurdenStatutes.trialDomain_attaches_the_108_standard
#print axioms JurisLean.Seams.BurdenStatutes.trialDomain_fails_part_two
#print axioms JurisLean.Seams.BurdenStatutes.trialDomain_fails_the_109_standard
#print axioms JurisLean.Seams.BurdenStatutes.trialDomain_holds_part_one
#print axioms JurisLean.Seams.BurdenStatutes.trialDomain_holds_part_three
#print axioms JurisLean.Seams.BurdenStatutes.trialDomain_is_not_lawful
#print axioms JurisLean.Seams.BurdenStatutes.vacuousDomain_fails_part_one
#print axioms JurisLean.Seams.BurdenStatutes.vacuousDomain_holds_part_three
#print axioms JurisLean.Seams.BurdenStatutes.vacuousDomain_holds_part_two
#print axioms JurisLean.Seams.BurdenStatutes.vacuousDomain_is_not_lawful
#print axioms JurisLean.Seams.CaseInput.case_closure_sound
#print axioms JurisLean.Seams.CaseInput.case_facts_in_closure
#print axioms JurisLean.Seams.CaseInput.sample_conclusion_in_closure
#print axioms JurisLean.Seams.ClaimBasis.carriesBasis_cons
#print axioms JurisLean.Seams.ClaimBasis.citedAt_head_or_tail
#print axioms JurisLean.Seams.ClaimBasis.citedAt_singleton_fields
#print axioms JurisLean.Seams.ClaimBasis.closure_premise_is_not_free
#print axioms JurisLean.Seams.ClaimBasis.defense_on_unestablished_is_inert
#print axioms JurisLean.Seams.ClaimBasis.established_cites_creation_basis
#print axioms JurisLean.Seams.ClaimBasis.exhaustive_refutation
#print axioms JurisLean.Seams.ClaimBasis.extinguished_cites_creation_basis
#print axioms JurisLean.Seams.ClaimBasis.extinguished_ne_established
#print axioms JurisLean.Seams.ClaimBasis.extinguished_never_revives
#print axioms JurisLean.Seams.ClaimBasis.fires_extinguished_is_never_true
#print axioms JurisLean.Seams.ClaimBasis.fires_notYet_obstacle_is_false
#print axioms JurisLean.Seams.ClaimBasis.notYet_ne_established
#print axioms JurisLean.Seams.ClaimBasis.order_matters_same_node_set_different_verdict
#print axioms JurisLean.Seams.ClaimBasis.reachable_but_not_established
#print axioms JurisLean.Seams.ClaimBasis.status_five_labels_pairwise_distinct
#print axioms JurisLean.Seams.ClaimBasis.step_leaves_notYet_fields
#print axioms JurisLean.Seams.ClaimBasis.suspended_cites_creation_basis
#print axioms JurisLean.Seams.ClaimBasis.suspended_ne_established
#print axioms JurisLean.Seams.ClaimBasis.unenforceable_cites_creation_basis
#print axioms JurisLean.Seams.ClaimBasis.unenforceable_ne_established
#print axioms JurisLean.Seams.ClaimBasis.walkStep
#print axioms JurisLean.Seams.ClaimBasis.walk_cons_cases
#print axioms JurisLean.Seams.ClaimBasis.walk_verdict_needs_basis
#print axioms JurisLean.Seams.ClaimBasis.witness_creation_basis_established
#print axioms JurisLean.Seams.ClaimBasis.witness_defense_defusal_restores
#print axioms JurisLean.Seams.ClaimBasis.witness_defense_suspends_not_extinguishes
#print axioms JurisLean.Seams.ClaimBasis.witness_enforceability_blocked
#print axioms JurisLean.Seams.ClaimBasis.witness_established_chain_is_cited
#print axioms JurisLean.Seams.ClaimBasis.witness_extinction_reaches_past_defense
#print axioms JurisLean.Seams.ClaimBasis.witness_restored_claim_still_cited
#print axioms JurisLean.Seams.ClaimBasis.witness_unmet_elements_stay_notYet
#print axioms JurisLean.Seams.FullProcess.admissibleState_st₀Empty
#print axioms JurisLean.Seams.FullProcess.admitted_receipt_has_derivation
#print axioms JurisLean.Seams.FullProcess.backflow_admitted_without_derivation
#print axioms JurisLean.Seams.FullProcess.backflow_record_in_ledger
#print axioms JurisLean.Seams.FullProcess.channelDisjointnessAt_any
#print axioms JurisLean.Seams.FullProcess.closure_is_not_uniform_claim
#print axioms JurisLean.Seams.FullProcess.conservation_along_trace
#print axioms JurisLean.Seams.FullProcess.coreStep_declaratory_id
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_append
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_declaratory
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_formative
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_historyRewrite
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_length_le
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_normBackflow
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_performance
#print axioms JurisLean.Seams.FullProcess.coreStep_ledger_terminating
#print axioms JurisLean.Seams.FullProcess.coreStep_perf_length_le
#print axioms JurisLean.Seams.FullProcess.coreStep_perf_performance
#print axioms JurisLean.Seams.FullProcess.coreStep_pile_unchanged
#print axioms JurisLean.Seams.FullProcess.coreStep_preserves_admissible
#print axioms JurisLean.Seams.FullProcess.declaratory_step_preserves_forms
#print axioms JurisLean.Seams.FullProcess.domAllows_full
#print axioms JurisLean.Seams.FullProcess.domainMember_dichotomy
#print axioms JurisLean.Seams.FullProcess.domainMember_full_of
#print axioms JurisLean.Seams.FullProcess.empty_not_forms
#print axioms JurisLean.Seams.FullProcess.empty_not_formsEver
#print axioms JurisLean.Seams.FullProcess.extConservationAlong
#print axioms JurisLean.Seams.FullProcess.extStep_in
#print axioms JurisLean.Seams.FullProcess.extStep_out
#print axioms JurisLean.Seams.FullProcess.extStep_preserves_admissible
#print axioms JurisLean.Seams.FullProcess.finite_trace_invariants_at_take_prefix
#print axioms JurisLean.Seams.FullProcess.finite_trace_preserves_legal_invariants
#print axioms JurisLean.Seams.FullProcess.forms_at_end_is_bounded_fold
#print axioms JurisLean.Seams.FullProcess.historyRewrite_breaks_appendOnly
#print axioms JurisLean.Seams.FullProcess.historyRewrite_breaks_ideograph
#print axioms JurisLean.Seams.FullProcess.human_reviewed_copy_never_admitted
#print axioms JurisLean.Seams.FullProcess.invariants_hold_under_any_out_of_domain
#print axioms JurisLean.Seams.FullProcess.length_append_singleton_eq
#print axioms JurisLean.Seams.FullProcess.length_take_le
#print axioms JurisLean.Seams.FullProcess.level_chain_is_strict
#print axioms JurisLean.Seams.FullProcess.mem_traceRecords_has_event
#print axioms JurisLean.Seams.FullProcess.nonadjudicative_trace_stabilizes_projection
#print axioms JurisLean.Seams.FullProcess.perfCountTrace_le_length
#print axioms JurisLean.Seams.FullProcess.perfWritingCount_le_one
#print axioms JurisLean.Seams.FullProcess.performStep_conserved_here
#print axioms JurisLean.Seams.FullProcess.performStep_values_bounded
#print axioms JurisLean.Seams.FullProcess.performTraceDemo_conserves
#print axioms JurisLean.Seams.FullProcess.performTraceDemo_inDomain
#print axioms JurisLean.Seams.FullProcess.performTraceDemo_shape_undecided
#print axioms JurisLean.Seams.FullProcess.performTraceDemo_state
#print axioms JurisLean.Seams.FullProcess.performance_step_preserves_forms
#print axioms JurisLean.Seams.FullProcess.pi_oscillates_witness
#print axioms JurisLean.Seams.FullProcess.pi_stability_fails_outside_domain
#print axioms JurisLean.Seams.FullProcess.preservation_is_domain_relative
#print axioms JurisLean.Seams.FullProcess.preservation_over_unit_type
#print axioms JurisLean.Seams.FullProcess.proposal_issues_neither_certificate_nor_status
#print axioms JurisLean.Seams.FullProcess.proposal_shaped_copy_never_admitted
#print axioms JurisLean.Seams.FullProcess.rcBackflow_level_ok
#print axioms JurisLean.Seams.FullProcess.rcBackflow_record_eq
#print axioms JurisLean.Seams.FullProcess.rcFormedSeeded_record_eq
#print axioms JurisLean.Seams.FullProcess.rcFormedSeeded_record_is_in_ledger
#print axioms JurisLean.Seams.FullProcess.receipt_has_semantic_derivation
#print axioms JurisLean.Seams.FullProcess.receipt_ledger_is_fruit_not_warrant
#print axioms JurisLean.Seams.FullProcess.repeated_proposal_never_reaches_attestation_rank
#print axioms JurisLean.Seams.FullProcess.rewriteTraceDemo_notInDomain
#print axioms JurisLean.Seams.FullProcess.runTraceExt_cons
#print axioms JurisLean.Seams.FullProcess.runTraceExt_ledger_append
#print axioms JurisLean.Seams.FullProcess.runTrace_afterFormedBackflow_ledger
#print axioms JurisLean.Seams.FullProcess.runTrace_all_declaratory_is_noop
#print axioms JurisLean.Seams.FullProcess.runTrace_append
#print axioms JurisLean.Seams.FullProcess.runTrace_backflowDemo_ledger
#print axioms JurisLean.Seams.FullProcess.runTrace_cons
#print axioms JurisLean.Seams.FullProcess.runTrace_eq_runTraceExt
#print axioms JurisLean.Seams.FullProcess.runTrace_formTermForm_ledger
#print axioms JurisLean.Seams.FullProcess.runTrace_formTerm_ledger
#print axioms JurisLean.Seams.FullProcess.runTrace_formedDemo_ledger
#print axioms JurisLean.Seams.FullProcess.runTrace_ledger_eq_append
#print axioms JurisLean.Seams.FullProcess.runTrace_ledger_length_eq
#print axioms JurisLean.Seams.FullProcess.runTrace_length_bound
#print axioms JurisLean.Seams.FullProcess.runTrace_nil
#print axioms JurisLean.Seams.FullProcess.runTrace_perf_length_le
#print axioms JurisLean.Seams.FullProcess.runTrace_perf_length_le_count
#print axioms JurisLean.Seams.FullProcess.runTrace_performDemo_ledger
#print axioms JurisLean.Seams.FullProcess.runTrace_performDemo_perf
#print axioms JurisLean.Seams.FullProcess.runTrace_pile_unchanged
#print axioms JurisLean.Seams.FullProcess.runTrace_rewrite_demo_ledger
#print axioms JurisLean.Seams.FullProcess.seeded_formsEver_relationDemo
#print axioms JurisLean.Seams.FullProcess.seeded_invariants_hold_under_backflow_semantics
#print axioms JurisLean.Seams.FullProcess.seeded_proposal_copy_not_admitted
#print axioms JurisLean.Seams.FullProcess.skipping_authority_receipt_not_valid
#print axioms JurisLean.Seams.FullProcess.traceBackflowDemo_notInDomain
#print axioms JurisLean.Seams.FullProcess.traceRecords_declaratory
#print axioms JurisLean.Seams.FullProcess.traceRecords_length_le
#print axioms JurisLean.Seams.FullProcess.traceRecords_performance
#print axioms JurisLean.Seams.FullProcess.trace_performs_and_keeps_history
#print axioms JurisLean.Seams.FullProcess.undecided_shapes_are_not_decided
#print axioms JurisLean.Seams.InstitutionalEffects.acc_le_foldMax
#print axioms JurisLean.Seams.InstitutionalEffects.append_is_ideographic
#print axioms JurisLean.Seams.InstitutionalEffects.applied_bounds
#print axioms JurisLean.Seams.InstitutionalEffects.applied_plus_outstanding_eq_amount
#print axioms JurisLean.Seams.InstitutionalEffects.effectKind_formative
#print axioms JurisLean.Seams.InstitutionalEffects.effectKind_formative_ne_performance_closed
#print axioms JurisLean.Seams.InstitutionalEffects.effectKind_performance
#print axioms JurisLean.Seams.InstitutionalEffects.effectKind_performance_ne_formative_closed
#print axioms JurisLean.Seams.InstitutionalEffects.effective_next_formative_iff
#print axioms JurisLean.Seams.InstitutionalEffects.effective_next_nonformative_iff
#print axioms JurisLean.Seams.InstitutionalEffects.everStep_true
#print axioms JurisLean.Seams.InstitutionalEffects.exists_maximal_in_ranked
#print axioms JurisLean.Seams.InstitutionalEffects.foldMax_cons
#print axioms JurisLean.Seams.InstitutionalEffects.foldMax_mem
#print axioms JurisLean.Seams.InstitutionalEffects.foldMax_nil
#print axioms JurisLean.Seams.InstitutionalEffects.foldMax_ub
#print axioms JurisLean.Seams.InstitutionalEffects.foldMax_ub_tail
#print axioms JurisLean.Seams.InstitutionalEffects.formative_effectKind_ne_performance
#print axioms JurisLean.Seams.InstitutionalEffects.formsB_append
#print axioms JurisLean.Seams.InstitutionalEffects.formsB_append_formed
#print axioms JurisLean.Seams.InstitutionalEffects.formsB_append_record
#print axioms JurisLean.Seams.InstitutionalEffects.formsB_append_terminated
#print axioms JurisLean.Seams.InstitutionalEffects.formsB_next_formative
#print axioms JurisLean.Seams.InstitutionalEffects.formsB_nil
#print axioms JurisLean.Seams.InstitutionalEffects.formsEverFold_append
#print axioms JurisLean.Seams.InstitutionalEffects.formsEverFold_cons
#print axioms JurisLean.Seams.InstitutionalEffects.formsEverFold_nil
#print axioms JurisLean.Seams.InstitutionalEffects.formsEverFold_of_formsFold
#print axioms JurisLean.Seams.InstitutionalEffects.formsEverFold_true
#print axioms JurisLean.Seams.InstitutionalEffects.formsEver_of_forms
#print axioms JurisLean.Seams.InstitutionalEffects.formsFold_append
#print axioms JurisLean.Seams.InstitutionalEffects.formsFold_cons
#print axioms JurisLean.Seams.InstitutionalEffects.formsFold_nil
#print axioms JurisLean.Seams.InstitutionalEffects.formsFold_nonmentioning
#print axioms JurisLean.Seams.InstitutionalEffects.forms_congruent_under_nonmentioning_suffix
#print axioms JurisLean.Seams.InstitutionalEffects.ledgerFormedDemo_forms
#print axioms JurisLean.Seams.InstitutionalEffects.ledger_can_express_termination
#print axioms JurisLean.Seams.InstitutionalEffects.next_declaratory_is_identity
#print axioms JurisLean.Seams.InstitutionalEffects.next_formative_is_append
#print axioms JurisLean.Seams.InstitutionalEffects.next_performance_is_identity
#print axioms JurisLean.Seams.InstitutionalEffects.next_terminating_is_append
#print axioms JurisLean.Seams.InstitutionalEffects.outstanding_never_negative
#print axioms JurisLean.Seams.InstitutionalEffects.overperformance_leaves_zero
#print axioms JurisLean.Seams.InstitutionalEffects.overperformance_witness_10_12
#print axioms JurisLean.Seams.InstitutionalEffects.performLedgerDemo_total
#print axioms JurisLean.Seams.InstitutionalEffects.performStep_conservation
#print axioms JurisLean.Seams.InstitutionalEffects.performStep_conservation_witness
#print axioms JurisLean.Seams.InstitutionalEffects.performance_appends_no_record
#print axioms JurisLean.Seams.InstitutionalEffects.performance_channels_are_disjoint
#print axioms JurisLean.Seams.InstitutionalEffects.performance_effectKind_ne_formative
#print axioms JurisLean.Seams.InstitutionalEffects.performance_not_creation_bool
#print axioms JurisLean.Seams.InstitutionalEffects.performance_witness_10_3
#print axioms JurisLean.Seams.InstitutionalEffects.priorityTableDemo_has_maximal
#print axioms JurisLean.Seams.InstitutionalEffects.priorityTableDemo_nonempty
#print axioms JurisLean.Seams.InstitutionalEffects.priority_route_keeps_projected
#print axioms JurisLean.Seams.InstitutionalEffects.projection_append_terminated
#print axioms JurisLean.Seams.InstitutionalEffects.projection_append_unrelated
#print axioms JurisLean.Seams.InstitutionalEffects.projection_of_append_matches_step
#print axioms JurisLean.Seams.InstitutionalEffects.projection_of_append_matches_step_terminating
#print axioms JurisLean.Seams.InstitutionalEffects.rank_lt_irreflexive
#print axioms JurisLean.Seams.InstitutionalEffects.rank_lt_transitive
#print axioms JurisLean.Seams.InstitutionalEffects.recordMentionsB_false
#print axioms JurisLean.Seams.InstitutionalEffects.recordMentionsB_true
#print axioms JurisLean.Seams.InstitutionalEffects.register_p_side
#print axioms JurisLean.Seams.InstitutionalEffects.routeTwo_dominates
#print axioms JurisLean.Seams.InstitutionalEffects.routeTwo_is_one_of_two
#print axioms JurisLean.Seams.InstitutionalEffects.routeTwo_never_invents_survival
#print axioms JurisLean.Seams.InstitutionalEffects.routeTwo_witness_3_7
#print axioms JurisLean.Seams.InstitutionalEffects.termination_breaks_projection
#print axioms JurisLean.Seams.InstitutionalEffects.termination_of_other_keeps_projection_witness
#print axioms JurisLean.Seams.InstitutionalEffects.termination_of_other_leaves_projection
#print axioms JurisLean.Seams.LegacyConeBridge.compose_dedup_with_next_hop
#print axioms JurisLean.Seams.LegacyConeBridge.compose_two_hops_galois
#print axioms JurisLean.Seams.LegacyConeBridge.derivable_is_legacy_node
#print axioms JurisLean.Seams.LegacyConeBridge.gc_image_preimage
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_hop2_clauses_compose_eq
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_hop3_edges_vanish
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_hop3_image_compose
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_hop3_nodeMap_compose
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_hop3_nodes_compose_eq
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_not_injective_general_form_is_false
#print axioms JurisLean.Seams.LegacyConeBridge.hop1_produces_no_attack_material
#print axioms JurisLean.Seams.LegacyConeBridge.hop2_drops_decisive_gate
#print axioms JurisLean.Seams.LegacyConeBridge.hop2_hop4_compose_conclusion_rule_eq
#print axioms JurisLean.Seams.LegacyConeBridge.hop3_drops_attack_kind
#print axioms JurisLean.Seams.LegacyConeBridge.hop3_injective_general_form_is_false
#print axioms JurisLean.Seams.LegacyConeBridge.hop3_off_diagram_edge_general_form_is_false
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_boundary_is_recorded
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_closed_carrier_args
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_closed_hop12
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_closed_hop12_conclusions
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_closed_hop13_edges
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_closed_hop13_nodes
#print axioms JurisLean.Seams.LegacyConeBridge.legacy_cone_bridge_closed_hop3_filter
#print axioms JurisLean.Seams.LegacyConeBridge.mem_conclusion_of_mem_rules
#print axioms JurisLean.Seams.LegacyConeBridge.offDiagramAttack_mem
#print axioms JurisLean.Seams.LegacyConeBridge.offDiagramAttack_witnessed
#print axioms JurisLean.Seams.Limitation.clarification_duty_is_level_blind
#print axioms JurisLean.Seams.Limitation.expiration_day_exists
#print axioms JurisLean.Seams.Limitation.fashi13_art66Clause3_closed_when_both_present
#print axioms JurisLean.Seams.Limitation.fashi13_art66Clause3_witness
#print axioms JurisLean.Seams.Limitation.interruption_restarts_the_clock
#print axioms JurisLean.Seams.Limitation.limitationPeriod_pos
#print axioms JurisLean.Seams.Limitation.obstacle_before_window_not_qualified
#print axioms JurisLean.Seams.Limitation.second_instance_still_owes_clarification
#print axioms JurisLean.Seams.Limitation.suspension_never_shortens
#print axioms JurisLean.Seams.Limitation.suspension_only_delays
#print axioms JurisLean.Seams.Limitation.suspension_remaining_month_counterexample
#print axioms JurisLean.Seams.Limitation.suspension_strictly_delays_when_inside
#print axioms JurisLean.Seams.PayoffEquilibrium.abs_two_close
#print axioms JurisLean.Seams.PayoffEquilibrium.approxNash_agrees_with_isNashPure_at_k10
#print axioms JurisLean.Seams.PayoffEquilibrium.approxNash_legalPay_k10
#print axioms JurisLean.Seams.PayoffEquilibrium.below_threshold_lawful_excluded
#print axioms JurisLean.Seams.PayoffEquilibrium.bestStrategy_node_false
#print axioms JurisLean.Seams.PayoffEquilibrium.bestStrategy_node_true
#print axioms JurisLean.Seams.PayoffEquilibrium.breach_profile_is_equilibrium_low
#print axioms JurisLean.Seams.PayoffEquilibrium.committed_bit_is_strictly_below_value
#print axioms JurisLean.Seams.PayoffEquilibrium.constStrategy_reads
#print axioms JurisLean.Seams.PayoffEquilibrium.dev_gain_two_eta
#print axioms JurisLean.Seams.PayoffEquilibrium.eTree_value
#print axioms JurisLean.Seams.PayoffEquilibrium.equilibrium_and_lawfulness_are_different_notions
#print axioms JurisLean.Seams.PayoffEquilibrium.equilibrium_status_upheld_yet_duty_unperformed
#print axioms JurisLean.Seams.PayoffEquilibrium.extPay_nash
#print axioms JurisLean.Seams.PayoffEquilibrium.external_equilibrium_reflects_legal
#print axioms JurisLean.Seams.PayoffEquilibrium.grids_realise_legalPay
#print axioms JurisLean.Seams.PayoffEquilibrium.high_grid_is_approx_at_adequate_sanction
#print axioms JurisLean.Seams.PayoffEquilibrium.isApproxNashGame_low_exact
#print axioms JurisLean.Seams.PayoffEquilibrium.lawful_iff_sanction_threshold
#print axioms JurisLean.Seams.PayoffEquilibrium.lawful_profile_not_equilibrium_low
#print axioms JurisLean.Seams.PayoffEquilibrium.legalPay_agrees_with_declaration
#print axioms JurisLean.Seams.PayoffEquilibrium.legalPay_grid_k10
#print axioms JurisLean.Seams.PayoffEquilibrium.legalPay_sue_perform_respondent
#print axioms JurisLean.Seams.PayoffEquilibrium.legalPay_sue_refuse_respondent
#print axioms JurisLean.Seams.PayoffEquilibrium.legal_payoff_grid
#print axioms JurisLean.Seams.PayoffEquilibrium.legal_payoff_preserved
#print axioms JurisLean.Seams.PayoffEquilibrium.legal_payoff_preserved_swapDocket
#print axioms JurisLean.Seams.PayoffEquilibrium.legal_payoff_two_eta_transfer
#print axioms JurisLean.Seams.PayoffEquilibrium.legal_payoff_two_eta_transfer_reads_as_two
#print axioms JurisLean.Seams.PayoffEquilibrium.no_pure_equilibrium_at_adequate_sanction
#print axioms JurisLean.Seams.PayoffEquilibrium.payoff_determined_by_status
#print axioms JurisLean.Seams.PayoffEquilibrium.play_bestStrategy
#print axioms JurisLean.Seams.PayoffEquilibrium.play_le_value
#print axioms JurisLean.Seams.PayoffEquilibrium.relabelStatus_preserves_respondent_payoff
#print axioms JurisLean.Seams.PayoffEquilibrium.relabelStatus_visible_on_claimant_side
#print axioms JurisLean.Seams.PayoffEquilibrium.sanction_pulls_back_lawful
#print axioms JurisLean.Seams.PayoffEquilibrium.sanctionedLoss_eq
#print axioms JurisLean.Seams.PayoffEquilibrium.strategy_quantifier_outside_value
#print axioms JurisLean.Seams.PayoffEquilibrium.swapDocket_involutive
#print axioms JurisLean.Seams.PayoffEquilibrium.swapDocket_involutive_fields
#print axioms JurisLean.Seams.PayoffEquilibrium.swapDocket_is_not_identity
#print axioms JurisLean.Seams.PayoffEquilibrium.two_eta_bound_is_tight
#print axioms JurisLean.Seams.PayoffEquilibrium.two_eta_transfer_Game
#print axioms JurisLean.Seams.PayoffEquilibrium.withinEtaGame_high_low
#print axioms JurisLean.Seams.PayoffEquilibrium.withinEta_legal_external
#print axioms JurisLean.Seams.PayoffEquilibrium.withinEta_one_sided
#print axioms JurisLean.Seams.PrecedentFlow.SignalDetectionContract.detectGap_detected_iff_nonempty
#print axioms JurisLean.Seams.PrecedentFlow.SignalDetectionContract.detected_is_strength_blind
#print axioms JurisLean.Seams.PrecedentFlow.SignalDetectionContract.separated_admits_error_free
#print axioms JurisLean.Seams.PrecedentFlow.SignalDetectionContract.uninformative_statistic_forces_an_error
#print axioms JurisLean.Seams.PrecedentFlow.applicableAtBool_true_iff
#print axioms JurisLean.Seams.PrecedentFlow.applicable_at_swap_after
#print axioms JurisLean.Seams.PrecedentFlow.applicable_at_swap_before
#print axioms JurisLean.Seams.PrecedentFlow.applicable_count_pending_after
#print axioms JurisLean.Seams.PrecedentFlow.applicable_count_pending_before
#print axioms JurisLean.Seams.PrecedentFlow.applicable_froms_swap_after
#print axioms JurisLean.Seams.PrecedentFlow.applicable_froms_swap_before
#print axioms JurisLean.Seams.PrecedentFlow.backflowIter_period_two
#print axioms JurisLean.Seams.PrecedentFlow.backflowIter_succ
#print axioms JurisLean.Seams.PrecedentFlow.backflowSetStep_not_a_system
#print axioms JurisLean.Seams.PrecedentFlow.backflowSetStep_not_mono
#print axioms JurisLean.Seams.PrecedentFlow.backflowStep_has_no_fixed_point
#print axioms JurisLean.Seams.PrecedentFlow.backflowStep_is_involution
#print axioms JurisLean.Seams.PrecedentFlow.backflowStep_ne
#print axioms JurisLean.Seams.PrecedentFlow.backflow_entry_is_not_vacuous
#print axioms JurisLean.Seams.PrecedentFlow.backflow_has_no_stable_stage
#print axioms JurisLean.Seams.PrecedentFlow.backflow_no_fixed_step
#print axioms JurisLean.Seams.PrecedentFlow.competence_shape
#print axioms JurisLean.Seams.PrecedentFlow.feedback_need_not_converge
#print axioms JurisLean.Seams.PrecedentFlow.intervalValid_supersedeRecord
#print axioms JurisLean.Seams.PrecedentFlow.late_publication_still_effective_in_interval
#print axioms JurisLean.Seams.PrecedentFlow.lower_court_draft_is_not_a_norm_layer_entry
#print axioms JurisLean.Seams.PrecedentFlow.lower_court_draft_unauthorized
#print axioms JurisLean.Seams.PrecedentFlow.mem_applicableVersions
#print axioms JurisLean.Seams.PrecedentFlow.monotoneIter_one_step_stable
#print axioms JurisLean.Seams.PrecedentFlow.norm_layer_entry_authorized
#print axioms JurisLean.Seams.PrecedentFlow.not_applicable_of_not_effective
#print axioms JurisLean.Seams.PrecedentFlow.observation_gate_does_not_determine_effectivity
#print axioms JurisLean.Seams.PrecedentFlow.precedent_update_preserves_norm_structure
#print axioms JurisLean.Seams.PrecedentFlow.supersedeRecord_drops_hit_active
#print axioms JurisLean.Seams.PrecedentFlow.supersedeRecord_keeps_nonActive
#print axioms JurisLean.Seams.PrecedentFlow.supersedeRecord_keeps_unhit
#print axioms JurisLean.Seams.PrecedentFlow.supersedeRecord_snapshot
#print axioms JurisLean.Seams.PrecedentFlow.supersedeRecord_status_dichotomy
#print axioms JurisLean.Seams.PrecedentFlow.unauthorized_output_is_not_a_norm
#print axioms JurisLean.Seams.PrecedentFlow.unauthorized_production_has_no_update_input
#print axioms JurisLean.Seams.PrecedentFlow.updateFires_demo
#print axioms JurisLean.Seams.PrecedentFlow.updateFires_silent_demo
#print axioms JurisLean.Seams.PrecedentFlow.update_changes_applicable_count
#print axioms JurisLean.Seams.PrecedentFlow.update_changes_applicable_roster
#print axioms JurisLean.Seams.PrecedentFlow.update_does_not_reach_before_effective_from
#print axioms JurisLean.Seams.PrecedentFlow.update_edges_wellFormed
#print axioms JurisLean.Seams.PrecedentFlow.update_introduces_applicable_record
#print axioms JurisLean.Seams.PrecedentFlow.update_is_noop_when_silent
#print axioms JurisLean.Seams.PrecedentFlow.update_is_not_noop
#print axioms JurisLean.Seams.PrecedentFlow.update_preserves_intervalValid
#print axioms JurisLean.Seams.PrecedentFlow.update_preserves_invalidated_records
#print axioms JurisLean.Seams.PrecedentFlow.update_silent_when_may_reference
#print axioms JurisLean.Seams.PrecedentFlow.update_touched_record_invalid
#print axioms JurisLean.Seams.PrecedentFlow.update_versions_fires
#print axioms JurisLean.Seams.PrecedentFlow.update_versions_silent
#print axioms JurisLean.Seams.Probability.TwoSidedBurden.allow_blind_to_compliant_side
#print axioms JurisLean.Seams.Probability.TwoSidedBurden.compliant_alone_does_not_open_gate
#print axioms JurisLean.Seams.Probability.TwoSidedBurden.compliant_side_changes_extension
#print axioms JurisLean.Seams.Probability.TwoSidedBurden.openGateData_gate
#print axioms JurisLean.Seams.Probability.TwoSidedBurden.twoSidedGate_false_of_no_compliant_proof
#print axioms JurisLean.Seams.Probability.TwoSidedBurden.twoSided_is_not_the_current_relation_witness
#print axioms JurisLean.Seams.Probability.allow_does_not_determine_amount
#print axioms JurisLean.Seams.Probability.allow_of_gate_closed
#print axioms JurisLean.Seams.Probability.allow_of_gate_open
#print axioms JurisLean.Seams.Probability.allowed_amount_nonneg_of_nonneg_agreed
#print axioms JurisLean.Seams.Probability.band_containment_is_not_allow
#print axioms JurisLean.Seams.Probability.basisTotal_le_sum_needs_nonneg
#print axioms JurisLean.Seams.Probability.basisTotal_le_sum_of_amounts
#print axioms JurisLean.Seams.Probability.beta_posterior_from_likelihood
#print axioms JurisLean.Seams.Probability.beta_predictive_bracket_survives_update
#print axioms JurisLean.Seams.Probability.choose_is_not_determined_by_allow
#print axioms JurisLean.Seams.Probability.clampReduction_in_band
#print axioms JurisLean.Seams.Probability.clamp_is_not_reduction
#print axioms JurisLean.Seams.Probability.deductionTotal_nonneg
#print axioms JurisLean.Seams.Probability.denotate_some_none
#print axioms JurisLean.Seams.Probability.denotation_blocked_without_policy
#print axioms JurisLean.Seams.Probability.denotation_independent_of_policy
#print axioms JurisLean.Seams.Probability.evMass_posterior_refined
#print axioms JurisLean.Seams.Probability.exact_amount_denotation
#print axioms JurisLean.Seams.Probability.exact_amount_denotation_is_currency_blind
#print axioms JurisLean.Seams.Probability.exception_does_not_rewrite_the_ordinary_gate
#print axioms JurisLean.Seams.Probability.exception_gate_does_not_read_bad_faith
#print axioms JurisLean.Seams.Probability.exception_gate_opens_on_explicit_finding
#print axioms JurisLean.Seams.Probability.exception_gate_requires_explicit_finding
#print axioms JurisLean.Seams.Probability.finding_does_not_require_the_threshold
#print axioms JurisLean.Seams.Probability.finite_distribution_to_pmf_apply
#print axioms JurisLean.Seams.Probability.finite_distribution_to_pmf_atom_le_one
#print axioms JurisLean.Seams.Probability.finite_distribution_to_pmf_hasSum
#print axioms JurisLean.Seams.Probability.finite_distribution_to_pmf_injective
#print axioms JurisLean.Seams.Probability.finite_distribution_to_pmf_mem_support
#print axioms JurisLean.Seams.Probability.finite_distribution_to_pmf_tsum
#print axioms JurisLean.Seams.Probability.lossBasedData_facts
#print axioms JurisLean.Seams.Probability.lossBasedData_overThirty
#print axioms JurisLean.Seams.Probability.maliciousData_choose
#print axioms JurisLean.Seams.Probability.maliciousData_clamp
#print axioms JurisLean.Seams.Probability.maliciousData_floor
#print axioms JurisLean.Seams.Probability.maliciousData_gate
#print axioms JurisLean.Seams.Probability.netRecoverable_may_be_negative
#print axioms JurisLean.Seams.Probability.ordinary_gate_still_blocks_maliciousExceptData
#print axioms JurisLean.Seams.Probability.otherGroundData_not_overThirty
#print axioms JurisLean.Seams.Probability.overThirtyTest_congr_badFaith
#print axioms JurisLean.Seams.Probability.overThirtyTest_congr_exception
#print axioms JurisLean.Seams.Probability.overThirtyTest_true_iff
#print axioms JurisLean.Seams.Probability.overThirtyThreshold_iff_excess
#print axioms JurisLean.Seams.Probability.overThirtyThreshold_iff_intTest
#print axioms JurisLean.Seams.Probability.posterior_readout_normalizes
#print axioms JurisLean.Seams.Probability.priorReadout_eq_dirWeights_zero
#print axioms JurisLean.Seams.Probability.prior_readout_normalizes
#print axioms JurisLean.Seams.Probability.rationalMass_evMass
#print axioms JurisLean.Seams.Probability.rationalMass_sum_eq_one
#print axioms JurisLean.Seams.Probability.reductionFloor_le_agreed
#print axioms JurisLean.Seams.Probability.reduction_admits_declared_conditions
#print axioms JurisLean.Seams.Probability.selection_transport_from_shared_mechanism
#print axioms JurisLean.Seams.Probability.shape_add_counts_pos
#print axioms JurisLean.Seams.Probability.thirty_percent_rational_exact
#print axioms JurisLean.Seams.Probability.threshold_does_not_determine_amount
#print axioms JurisLean.Seams.Probability.threshold_does_not_force_the_finding
#print axioms JurisLean.Seams.Probability.transport_boundary_needs_nesting
#print axioms JurisLean.Seams.Probability.transport_regime_positivity
#print axioms JurisLean.Seams.Probability.unclaimed_item_does_not_deduct
#print axioms JurisLean.Seams.Probability.unforeseen_component_drops_out
#print axioms JurisLean.Seams.ReductionConditions2.all_new_bits_open_still_cannot_pass_malicious_base
#print axioms JurisLean.Seams.ReductionConditions2.allowC_admits_recordChoose
#print axioms JurisLean.Seams.ReductionConditions2.allowC_blind_to_noAdjustmentClause
#print axioms JurisLean.Seams.ReductionConditions2.allowC_iff_decidable
#print axioms JurisLean.Seams.ReductionConditions2.allowC_of_gate_closed
#print axioms JurisLean.Seams.ReductionConditions2.allowC_of_gate_open_band
#print axioms JurisLean.Seams.ReductionConditions2.allow_blind_to_foreseeable_cap
#print axioms JurisLean.Seams.ReductionConditions2.allow_blind_to_malicious_register
#print axioms JurisLean.Seams.ReductionConditions2.allow_blind_to_programme_bits
#print axioms JurisLean.Seams.ReductionConditions2.clarification_changes_extension
#print axioms JurisLean.Seams.ReductionConditions2.compliant_proof_alone_does_not_open_gate
#print axioms JurisLean.Seams.ReductionConditions2.floor_capRecord_openBaseB_100
#print axioms JurisLean.Seams.ReductionConditions2.floor_capRecord_openBaseB_300
#print axioms JurisLean.Seams.ReductionConditions2.floor_malRecord_openBaseB_off
#print axioms JurisLean.Seams.ReductionConditions2.floor_programmeRecord_openBaseA
#print axioms JurisLean.Seams.ReductionConditions2.foreseeable_cap_changes_extension
#print axioms JurisLean.Seams.ReductionConditions2.gate_malRecord_on
#print axioms JurisLean.Seams.ReductionConditions2.gate_programmeRecord_on
#print axioms JurisLean.Seams.ReductionConditions2.like_standard_off_closes_gate
#print axioms JurisLean.Seams.ReductionConditions2.malicious_register_changes_extension
#print axioms JurisLean.Seams.ReductionConditions2.new_bits_never_open_base_closed_gate
#print axioms JurisLean.Seams.ReductionConditions2.not_Allow_of_gate_open_and_lt_floor
#print axioms JurisLean.Seams.ReductionConditions2.not_allowC_of_gate_closed
#print axioms JurisLean.Seams.ReductionConditions2.oldFloor_openBaseA
#print axioms JurisLean.Seams.ReductionConditions2.oldFloor_openBaseB
#print axioms JurisLean.Seams.ReductionConditions2.one_sided_burden_is_not_enough
#print axioms JurisLean.Seams.ReductionConditions2.openBaseA_oldGate
#print axioms JurisLean.Seams.ReductionConditions2.openBaseB_oldGate
#print axioms JurisLean.Seams.ReductionConditions2.recordFloor_le_agreed
#print axioms JurisLean.Seams.ReductionConditions2.recordFloor_le_reductionFloor
#print axioms JurisLean.Seams.ReductionConditions2.recordGate_blind_to_noAdjustmentClause
#print axioms JurisLean.Seams.ReductionConditions2.recordGate_false_of_no_programme_entry
#print axioms JurisLean.Seams.ReductionConditions2.recordGate_neutral_of_oldGate_true
#print axioms JurisLean.Seams.ReductionConditions2.recordGate_true_implies_oldGate_true
#print axioms JurisLean.Seams.ReductionConditions2.reductionGate_reads_only_base
#print axioms JurisLean.Seams.Representation.castUp_coverageFails
#print axioms JurisLean.Seams.Representation.castUp_retraction_roundTrip
#print axioms JurisLean.Seams.Representation.coverage_alone_has_no_inverse_roundtrip
#print axioms JurisLean.Seams.Representation.coverage_is_genuinely_extra
#print axioms JurisLean.Seams.Representation.dropDown_has_section
#print axioms JurisLean.Seams.Representation.dropDown_not_injective
#print axioms JurisLean.Seams.Representation.dropDown_surjective
#print axioms JurisLean.Seams.Representation.injective_of_roundtrip
#print axioms JurisLean.Seams.Representation.iso_of_roundtrip_and_cover
#print axioms JurisLean.Seams.Representation.jointDiag_coverage
#print axioms JurisLean.Seams.Representation.jointDiag_roundTrip
#print axioms JurisLean.Seams.Representation.joint_diagonal_injective
#print axioms JurisLean.Seams.Representation.joint_legal_model_exists
#print axioms JurisLean.Seams.Representation.joint_legal_model_is_isomorphic_to_domain
#print axioms JurisLean.Seams.Representation.joint_model_is_not_collapsed
#print axioms JurisLean.Seams.Representation.joint_obs₁_agrees
#print axioms JurisLean.Seams.Representation.joint_obs₂_agrees
#print axioms JurisLean.Seams.Representation.joint_projections_agree_on_declared
#print axioms JurisLean.Seams.Representation.layerRegister_roundTrip
#print axioms JurisLean.Seams.Representation.layerStatus_coverage
#print axioms JurisLean.Seams.Representation.layerStatus_obs_separates
#print axioms JurisLean.Seams.Representation.layerStatus_roundTrip
#print axioms JurisLean.Seams.Representation.no_equiv_for_castUp
#print axioms JurisLean.Seams.Representation.obsModel_roundTrip
#print axioms JurisLean.Seams.Representation.obsModel_unique
#print axioms JurisLean.Seams.Representation.observation_agreement_does_not_imply_equality
#print axioms JurisLean.Seams.Representation.observations_do_not_separate_until_declared
#print axioms JurisLean.Seams.Representation.representation_observations_preserved
#print axioms JurisLean.Seams.Representation.representation_scope
#print axioms JurisLean.Seams.Representation.separating_fragment_agreement_implies_equality
#print axioms JurisLean.Seams.SanctionInterest.art264_amount_is_not_a_fixed_sum
#print axioms JurisLean.Seams.SanctionInterest.art264_obligationShape_holds
#print axioms JurisLean.Seams.SanctionInterest.doubleInterestOfAmount_apply
#print axioms JurisLean.Seams.SanctionInterest.doubleInterestOfAmount_case_10w_100d
#print axioms JurisLean.Seams.SanctionInterest.doubleInterestOfAmount_negative_is_negative
#print axioms JurisLean.Seams.SanctionInterest.doubleInterestOfAmount_negative_not_zero
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_Iv_bounds
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_add_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_case_100w_365d
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_case_10w_100d
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_case_10w_5714d
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_case_10w_5715d
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_case_1w_1d
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_cleared
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_ge_principal
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_injective_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_monotone_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_monotone_principal
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_mul_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_nonneg
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_partial_payment_gap
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_scale_principal
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_strict_mono_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_sub_principal
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_succ_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_zero_days
#print axioms JurisLean.Seams.SanctionInterest.doubleInterest_zero_principal
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_cross_multiplication
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_eq_seven_over_fourthousand
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_eq_wanfen_yi_dian_qi_wu
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_lt_one
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_matches_unique
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_pos
#print axioms JurisLean.Seams.SanctionInterest.sanctionDailyRate_times_40000_eq_7
#print axioms JurisLean.Seams.SanctionInterest.sanction_amount_is_rule_blind
#print axioms JurisLean.Seams.SanctionInterest.sanction_days_5714_5715_int_window
#print axioms JurisLean.Seams.SanctionInterest.sanction_period_days_obligation_failure_changes_amount
#print axioms JurisLean.Seams.SanctionInterest.sanction_period_rule_gap_changes_amount
#print axioms JurisLean.Seams.SanctionInterest.sanction_single_basis_overstates
#print axioms JurisLean.Seams.SanctionInterest.sanction_threshold_concrete
#print axioms JurisLean.Seams.SourceNorms.closure_is_model
#print axioms JurisLean.Seams.SourceNorms.closure_only_entailed
#print axioms JurisLean.Seams.SourceNorms.entailed_in_closure
#print axioms JurisLean.Seams.SourceNorms.entailed_only_in_univ
#print axioms JurisLean.Seams.SourceNorms.exists_maximal_acyclic
#print axioms JurisLean.Seams.SourceNorms.exists_maximal_by_rank
#print axioms JurisLean.Seams.SourceNorms.horn_closure_semantic_iff
#print axioms JurisLean.Seams.SourceNorms.isModel_univ
#print axioms JurisLean.Seams.SourceNorms.iter_within_model
#print axioms JurisLean.Seams.SourceNorms.maximal_left_of_rank_tie
#print axioms JurisLean.Seams.SourceNorms.maximal_right_of_rank_tie
#print axioms JurisLean.Seams.SourceNorms.negLiteralStep_not_TH
#print axioms JurisLean.Seams.SourceNorms.negLiteralStep_not_mono
#print axioms JurisLean.Seams.SourceNorms.negated_step_one_step_not_entailed
#print axioms JurisLean.Seams.SourceNorms.no_priority_cycle
#print axioms JurisLean.Seams.SourceNorms.no_priority_cycle_walk
#print axioms JurisLean.Seams.SourceNorms.outranksBy_no_cycle
#print axioms JurisLean.Seams.SourceNorms.p015_const_is_maximal
#print axioms JurisLean.Seams.SourceNorms.p015_exists_maximal
#print axioms JurisLean.Seams.SourceNorms.p015_none_is_not_no_maximal
#print axioms JurisLean.Seams.SourceNorms.p015_some_not_unique_maximal
#print axioms JurisLean.Seams.SourceNorms.rank_tie_not_none
#print axioms JurisLean.Seams.SourceNorms.resolveConflict_agrees_with_maximal_on_demo
#print axioms JurisLean.Seams.SourceNorms.resolveConflict_none_is_rank_tie
#print axioms JurisLean.Seams.SourceNorms.resolveConflict_none_neither_outranks
#print axioms JurisLean.Seams.SourceNorms.resolveConflict_some_right_of_rank
#print axioms JurisLean.Seams.SourceNorms.resolveConflict_some_selects_maximal
#print axioms JurisLean.Seams.SourceNorms.resolveConflict_tie_value_in
#print axioms JurisLean.Seams.SourceNorms.step_within_model
#print axioms JurisLean.Seams.StatuteChain.amountBridge_order_iff
#print axioms JurisLean.Seams.StatuteChain.amountBridge_subtraction_disagrees
#print axioms JurisLean.Seams.StatuteChain.case_burden_field_is_free_data
#print axioms JurisLean.Seams.StatuteChain.case_data_does_not_imply_gate_input
#print axioms JurisLean.Seams.StatuteChain.chain_L1_closure_hop
#print axioms JurisLean.Seams.StatuteChain.chain_L1_derived_support_true
#print axioms JurisLean.Seams.StatuteChain.chain_L2_finalDerivable
#print axioms JurisLean.Seams.StatuteChain.chain_L2_hop
#print axioms JurisLean.Seams.StatuteChain.chain_L2_not_defeated
#print axioms JurisLean.Seams.StatuteChain.chain_aaf_args_eq
#print axioms JurisLean.Seams.StatuteChain.chain_aaf_eq
#print axioms JurisLean.Seams.StatuteChain.chain_admissible_iff
#print axioms JurisLean.Seams.StatuteChain.chain_amount_declared_choice_admitted
#print axioms JurisLean.Seams.StatuteChain.chain_amount_faces_meet_only_numerically
#print axioms JurisLean.Seams.StatuteChain.chain_amount_hop
#print axioms JurisLean.Seams.StatuteChain.chain_art108_finding_fires
#print axioms JurisLean.Seams.StatuteChain.chain_art90_gate_has_input_witness
#print axioms JurisLean.Seams.StatuteChain.chain_art90_two_readings_coherent
#print axioms JurisLean.Seams.StatuteChain.chain_art91_allocation_hop
#print axioms JurisLean.Seams.StatuteChain.chain_art91_clause_is_decidable
#print axioms JurisLean.Seams.StatuteChain.chain_atom_eq
#print axioms JurisLean.Seams.StatuteChain.chain_atom_is_the_clause_two_slot
#print axioms JurisLean.Seams.StatuteChain.chain_collapse_from_the_109_tier
#print axioms JurisLean.Seams.StatuteChain.chain_disputed_eq
#print axioms JurisLean.Seams.StatuteChain.chain_evalDom_eq
#print axioms JurisLean.Seams.StatuteChain.chain_gate_input_still_adopted_at_round0
#print axioms JurisLean.Seams.StatuteChain.chain_naming_hop_closes_witness
#print axioms JurisLean.Seams.StatuteChain.chain_naming_is_constant
#print axioms JurisLean.Seams.StatuteChain.chain_naming_uniqueness
#print axioms JurisLean.Seams.StatuteChain.chain_norms_eq
#print axioms JurisLean.Seams.StatuteChain.chain_phrases_are_distinct
#print axioms JurisLean.Seams.StatuteChain.chain_pol_eq
#print axioms JurisLean.Seams.StatuteChain.chain_pol_support_is_horn_derived
#print axioms JurisLean.Seams.StatuteChain.chain_pol_support_on_two_labels
#print axioms JurisLean.Seams.StatuteChain.chain_seam_args_eq_instance_args
#print axioms JurisLean.Seams.StatuteChain.chain_seam_label2_eq
#print axioms JurisLean.Seams.StatuteChain.chain_seam_label_eq
#print axioms JurisLean.Seams.StatuteChain.chain_stableKernel_eq
#print axioms JurisLean.Seams.StatuteChain.chain_subject_divergence
#print axioms JurisLean.Seams.StatuteChain.chain_tier_attaches_108
#print axioms JurisLean.Seams.StatuteChain.chain_tier_attaches_109
#print axioms JurisLean.Seams.StatuteChain.chain_tier_gates_are_distinct_on_the_carrier
#print axioms JurisLean.Seams.StatuteChain.chain_tier_hop
#print axioms JurisLean.Seams.StatuteChain.chain_tier_material_is_a_strict_hierarchy
#print axioms JurisLean.Seams.StatuteChain.chain_tier_part_one
#print axioms JurisLean.Seams.StatuteChain.chain_tier_part_two
#print axioms JurisLean.Seams.StatuteChain.chain_zero_in_kernel
#print axioms JurisLean.Seams.StatuteChain.instanceM_observation_is_the_declared_one
#print axioms JurisLean.Seams.StatuteChain.instanceM_pol_not_adopted_consistent
#print axioms JurisLean.Seams.StatuteChain.instanceM_sanction_default_is_zero
#print axioms JurisLean.Seams.StatuteChain.observation_does_not_touch_adoption
#print axioms JurisLean.Seams.StatuteChain.observation_reports_something
#print axioms JurisLean.Seams.StatuteChain.sanction_slot_can_carry_the_performance_amount
#print axioms JurisLean.Seams.StatuteChain.sanction_slot_reads_the_sanction_module
#print axioms JurisLean.Seams.StatuteChain.statuteChain_on_instanceM
#print axioms JurisLean.Seams.StatuteChain.statuteChain_reaches_the_one_closed_instance
#print axioms JurisLean.Seams.Temporal.IntertemporalLawSignature.withRetroFalse_preserves_wellFormed
#print axioms JurisLean.Seams.Temporal.addDays_commutes_with_embedding
#print axioms JurisLean.Seams.Temporal.aggregate_add_arrival_insensitive
#print axioms JurisLean.Seams.Temporal.dayToTimePoint_inj
#print axioms JurisLean.Seams.Temporal.dayToTimePoint_toNat_round
#print axioms JurisLean.Seams.Temporal.epochDay_dayToTimePoint
#print axioms JurisLean.Seams.Temporal.evidenceAdmissible_iff
#print axioms JurisLean.Seams.Temporal.foldr_add_arrival_insensitive
#print axioms JurisLean.Seams.Temporal.instantToDisplay_distinguishes
#print axioms JurisLean.Seams.Temporal.instantToDisplay_separates_three
#print axioms JurisLean.Seams.Temporal.instantToInterval_distinguishes
#print axioms JurisLean.Seams.Temporal.instantToInterval_inj
#print axioms JurisLean.Seams.Temporal.intersection_agrees_with_contains_set
#print axioms JurisLean.Seams.Temporal.intersection_some_of_contains_both
#print axioms JurisLean.Seams.Temporal.intertemporal_signature_preserves_effective_day
#print axioms JurisLean.Seams.Temporal.intervalToDisplay_distinguishes
#print axioms JurisLean.Seams.Temporal.intervalToInstant_instantToInterval
#print axioms JurisLean.Seams.Temporal.invalidation_marker_computes_nothing
#print axioms JurisLean.Seams.Temporal.late_insert_changes_noncommutative
#print axioms JurisLean.Seams.Temporal.late_without_good_cause_barred_general
#print axioms JurisLean.Seams.Temporal.legal_time_nonanticipation
#print axioms JurisLean.Seams.Temporal.ltl_always_implies_pointwise
#print axioms JurisLean.Seams.Temporal.ltl_always_of_pointwise
#print axioms JurisLean.Seams.Temporal.ltl_always_transition_independent
#print axioms JurisLean.Seams.Temporal.natToInterval_distinguishes
#print axioms JurisLean.Seams.Temporal.natToInterval_endpoints
#print axioms JurisLean.Seams.Temporal.natToInterval_valid
#print axioms JurisLean.Seams.Temporal.no_unified_time_carrier_yet
#print axioms JurisLean.Seams.Temporal.nonanticipation_computed_agrees
#print axioms JurisLean.Seams.Temporal.p049_frozen_witness_recovered
#print axioms JurisLean.Seams.Temporal.reordering_requires_recomputation
#print axioms JurisLean.Seams.Temporal.shiftInterval_valid
#print axioms JurisLean.Seams.Temporal.shift_contains_iff
#print axioms JurisLean.Seams.Temporal.timePointToDisplay_distinguishes
#print axioms JurisLean.Seams.Temporal.timePointToInterval_distinguishes
#print axioms JurisLean.Seams.Temporal.timePointToInterval_endpoints
#print axioms JurisLean.Seams.Temporal.trunc_asOf_append_future_irrelevant
#print axioms JurisLean.Seams.Temporal.trunc_of_all_future
#print axioms JurisLean.Seams.Temporal.trunc_sound
#print axioms JurisLean.Seams.Temporal.trunc_view_congr
#print axioms JurisLean.Seams.Transitions.F_args_eq_args_of_attacks_empty
#print axioms JurisLean.Seams.Transitions.aafNoExceptions_attacks_eq_empty
#print axioms JurisLean.Seams.Transitions.args_are_named_closure
#print axioms JurisLean.Seams.Transitions.art64_baseSet_eq_singleton
#print axioms JurisLean.Seams.Transitions.art64_conclusive_is_the_reduction_claim
#print axioms JurisLean.Seams.Transitions.art64_layers_keep_the_sides_apart
#print axioms JurisLean.Seams.Transitions.art64_no_adjustment_defeated
#print axioms JurisLean.Seams.Transitions.art64_no_adjustment_rejected_at_round1
#print axioms JurisLean.Seams.Transitions.art64_outcome_is_one_sided
#print axioms JurisLean.Seams.Transitions.art64_policy_is_adopted_consistent
#print axioms JurisLean.Seams.Transitions.art64_reduction_claim_adopted
#print axioms JurisLean.Seams.Transitions.art64_rejection_is_extra_content
#print axioms JurisLean.Seams.Transitions.art64_request_is_never_defeated
#print axioms JurisLean.Seams.Transitions.attack_no_adjustment_to_reduction
#print axioms JurisLean.Seams.Transitions.attack_reduction_to_no_adjustment
#print axioms JurisLean.Seams.Transitions.attackers_eq_empty_of_attacks_empty
#print axioms JurisLean.Seams.Transitions.attacks_only_between_derived
#print axioms JurisLean.Seams.Transitions.baseSet_policyOf_eq_args
#print axioms JurisLean.Seams.Transitions.conflict_arg_has_attacker
#print axioms JurisLean.Seams.Transitions.conflict_args_eq_or
#print axioms JurisLean.Seams.Transitions.conflict_baseSet_empty
#print axioms JurisLean.Seams.Transitions.conflict_never_adopted_obligation
#print axioms JurisLean.Seams.Transitions.conflict_no_adjustment_final_undetermined
#print axioms JurisLean.Seams.Transitions.conflict_not_final_derivable_obligation
#print axioms JurisLean.Seams.Transitions.conflict_rounds_empty
#print axioms JurisLean.Seams.Transitions.encode_ne
#print axioms JurisLean.Seams.Transitions.exceptionEdges_noExc_eq_empty
#print axioms JurisLean.Seams.Transitions.horn_derived_is_admissible
#print axioms JurisLean.Seams.Transitions.naRule_mem_rules
#print axioms JurisLean.Seams.Transitions.named_closure_within_args
#print axioms JurisLean.Seams.Transitions.noPremiseRule_in_closure
#print axioms JurisLean.Seams.Transitions.no_adjustment_derived
#print axioms JurisLean.Seams.Transitions.no_adjustment_in_args
#print axioms JurisLean.Seams.Transitions.not_admissible_not_in_closure
#print axioms JurisLean.Seams.Transitions.only_no_adjustment_attacks_reduction_claim
#print axioms JurisLean.Seams.Transitions.policyClosed_obligation_for
#print axioms JurisLean.Seams.Transitions.rcRule_mem_rules
#print axioms JurisLean.Seams.Transitions.reduction_claim_derived_obligation
#print axioms JurisLean.Seams.Transitions.reduction_claim_support_is_true
#print axioms JurisLean.Seams.Transitions.reduction_in_args
#print axioms JurisLean.Seams.Transitions.rejectedStep_empty_empty
#print axioms JurisLean.Seams.Transitions.transitions_boundary_is_recorded
#print axioms JurisLean.Seams.Transitions.unsupported_not_in_base_of_consistent
#print axioms JurisLean.Seams.Uncertainty.anchor_output_is_inside_band
#print axioms JurisLean.Seams.Uncertainty.bridge_fails_without_positivity
#print axioms JurisLean.Seams.Uncertainty.bridge_fails_without_support_finiteness
#print axioms JurisLean.Seams.Uncertainty.certificate_rejects_vacuous_interval
#print axioms JurisLean.Seams.Uncertainty.cleanEvidenceMass_cons_clean
#print axioms JurisLean.Seams.Uncertainty.cleanEvidenceMass_cons_tainted
#print axioms JurisLean.Seams.Uncertainty.cleanEvidenceMass_eq_on_clean_inputs
#print axioms JurisLean.Seams.Uncertainty.cleanEvidenceMass_nil
#print axioms JurisLean.Seams.Uncertainty.condition_then_contaminate_is_three_quarters
#print axioms JurisLean.Seams.Uncertainty.contamination_and_conditioning_do_not_commute
#print axioms JurisLean.Seams.Uncertainty.copying_tainted_input_never_improves_share
#print axioms JurisLean.Seams.Uncertainty.declared_radius_certificate_is_admitted
#print axioms JurisLean.Seams.Uncertainty.finite_positive_support_truth_bridge
#print axioms JurisLean.Seams.Uncertainty.finite_positive_support_truth_mass_iff
#print axioms JurisLean.Seams.Uncertainty.massSum_cons
#print axioms JurisLean.Seams.Uncertainty.nn_interval_certificate_sound_of_two_inputs_two_hidden_one_output
#print axioms JurisLean.Seams.Uncertainty.no_positive_normalisation_on_growing_windows
#print axioms JurisLean.Seams.Uncertainty.not_clean_of_tainted
#print axioms JurisLean.Seams.Uncertainty.posterior_preserves_positive_truth_mass
#print axioms JurisLean.Seams.Uncertainty.probability_one_on_not_established_allows_truth_true
#print axioms JurisLean.Seams.Uncertainty.probability_one_on_truth_event_still_allows_not_established
#print axioms JurisLean.Seams.Uncertainty.probe_agreement_bounds_no_stability_constant
#print axioms JurisLean.Seams.Uncertainty.rational_target_has_no_least_error
#print axioms JurisLean.Seams.Uncertainty.sum_bool_eq
#print axioms JurisLean.Seams.Uncertainty.taintCleanList_cons_clean
#print axioms JurisLean.Seams.Uncertainty.taintCleanList_cons_tainted
#print axioms JurisLean.Seams.Uncertainty.tainted_ne_clean
#print axioms JurisLean.Seams.Uncertainty.totalEvidenceMass_cons
#print axioms JurisLean.Seams.Uncertainty.totalEvidenceMass_nil
#print axioms JurisLean.Seams.Uncertainty.uncertainty_allowed_has_two_members
#print axioms JurisLean.Seams.Uncertainty.uncertainty_allowed_is_not_a_singleton
#print axioms JurisLean.Seams.Uncertainty.uncertainty_allowed_non_singleton_with_singleton_kernel
#print axioms JurisLean.Seams.Uncertainty.uncertainty_kernel_is_a_singleton
#print axioms JurisLean.Seams.Uncertainty.vacuous_interval_is_not_admitted
#print axioms JurisLean.Seams.Uncertainty.window_mass_is_positive
#print axioms JurisLean.Seams.Uncertainty.window_mass_stays_below_one
#print axioms JurisLean.Seams.Uncertainty.xuWeightOne_apply
#print axioms JurisLean.Seams.Uncertainty.xuc_case_clean_list
#print axioms JurisLean.Seams.Uncertainty.xuc_case_clean_mass
#print axioms JurisLean.Seams.Uncertainty.xuc_case_share
#print axioms JurisLean.Seams.Uncertainty.xuc_case_total_mass
#print axioms JurisLean.Seams.Uncertainty.xuc_conditioning_denominator_is_clean_mass
#print axioms JurisLean.Seams.Uncertainty.xuc_out_at_two_one
#print axioms JurisLean.Seams.Uncertainty.zero_radius_band_does_not_cover_other_inputs
#print axioms JurisLean.Seams.UnifiedAdmission.accepted_has_legal_basis
#print axioms JurisLean.Seams.UnifiedAdmission.admission_reaches_fixed_point
#print axioms JurisLean.Seams.UnifiedAdmission.admittedRounds_bounded
#print axioms JurisLean.Seams.UnifiedAdmission.admittedStep_bounded
#print axioms JurisLean.Seams.UnifiedAdmission.admittedStep_mono
#print axioms JurisLean.Seams.UnifiedAdmission.basisValidB_iff
#print axioms JurisLean.Seams.UnifiedAdmission.burden_failure_issue_scoped
#print axioms JurisLean.Seams.UnifiedAdmission.burden_failure_not_ontic_negation
#print axioms JurisLean.Seams.UnifiedAdmission.mem_step_grants_iff
#print axioms JurisLean.Seams.UnifiedAnalysis.cartesian_point_infeasible
#print axioms JurisLean.Seams.UnifiedAnalysis.error_not_court_judgment
#print axioms JurisLean.Seams.UnifiedAnalysis.hull_monotone
#print axioms JurisLean.Seams.UnifiedAnalysis.joint_interior_witness
#print axioms JurisLean.Seams.UnifiedAnalysis.missing_propagates_scope
#print axioms JurisLean.Seams.UnifiedAnalysis.outer_compose_stays_outer
#print axioms JurisLean.Seams.UnifiedAnalysis.prob_union_bound
#print axioms JurisLean.Seams.UnifiedAnalysis.unrelated_continue
#print axioms JurisLean.Seams.UnifiedArgumentation.child_concl_mem_attackTargets
#print axioms JurisLean.Seams.UnifiedArgumentation.defeat_iff_summaryDefeat
#print axioms JurisLean.Seams.UnifiedArgumentation.defeat_implies_summaryDefeat
#print axioms JurisLean.Seams.UnifiedArgumentation.gateDefeat_iff_summaryDefeat
#print axioms JurisLean.Seams.UnifiedArgumentation.gateDefeat_implies_summary
#print axioms JurisLean.Seams.UnifiedArgumentation.head_mem_attackTargets
#print axioms JurisLean.Seams.UnifiedArgumentation.mem_attackTargets_of_child
#print axioms JurisLean.Seams.UnifiedArgumentation.mem_gateTargets_of_child
#print axioms JurisLean.Seams.UnifiedArgumentation.own_gate_mem_gateTargets
#print axioms JurisLean.Seams.UnifiedArgumentation.rule_target_mem_attackTargets
#print axioms JurisLean.Seams.UnifiedArgumentation.summaryDefeat_implies_defeat
#print axioms JurisLean.Seams.UnifiedArgumentation.summary_implies_gateDefeat
#print axioms JurisLean.Seams.UnifiedBeta.cmpEnc_decided_is_true
#print axioms JurisLean.Seams.UnifiedBeta.exists_pow_two_thirds_lt
#print axioms JurisLean.Seams.UnifiedBeta.one_div_lt_of_lt_mul
#print axioms JurisLean.Seams.UnifiedBeta.pow_two_thirds_le
#print axioms JurisLean.Seams.UnifiedBeta.refN_sound
#print axioms JurisLean.Seams.UnifiedBeta.refN_width
#print axioms JurisLean.Seams.UnifiedBeta.strict_comparison_eventually_found
#print axioms JurisLean.Seams.UnifiedBeta.width_nonneg
#print axioms JurisLean.Seams.UnifiedBetaDomain.Mb_le
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_continuous
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_deriv
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_eq_integral
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_eq_normed
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_mixable
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_one
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_rat_cast
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_rat_comparable
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_strictMonoOn
#print axioms JurisLean.Seams.UnifiedBetaDomain.bernCdf_zero
#print axioms JurisLean.Seams.UnifiedBetaDomain.betaB_lower
#print axioms JurisLean.Seams.UnifiedBetaDomain.betaB_pos
#print axioms JurisLean.Seams.UnifiedBetaDomain.cdfEnc_real
#print axioms JurisLean.Seams.UnifiedBetaDomain.cdfEnc_width
#print axioms JurisLean.Seams.UnifiedBetaDomain.cdfWidthFromRho
#print axioms JurisLean.Seams.UnifiedBetaDomain.choose_mul_left
#print axioms JurisLean.Seams.UnifiedBetaDomain.choose_mul_right
#print axioms JurisLean.Seams.UnifiedBetaDomain.component_quantile_average_counterexample
#print axioms JurisLean.Seams.UnifiedBetaDomain.div_mem_enclosure
#print axioms JurisLean.Seams.UnifiedBetaDomain.exists_grid_N
#print axioms JurisLean.Seams.UnifiedBetaDomain.exists_precision_schedule
#print axioms JurisLean.Seams.UnifiedBetaDomain.exists_tail_budget
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf11_deriv
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf11_one
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf11_zero
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf12_deriv
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf12_one
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf12_zero
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf21_deriv
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf21_one
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf21_zero
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf22_deriv
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf22_enclosure_from_half
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf22_one
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf22_symm
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfCdf22_zero
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfColInt
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfConst12
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfConst21
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfConst22
#print axioms JurisLean.Seams.UnifiedBetaDomain.halfDens22_integrable
#print axioms JurisLean.Seams.UnifiedBetaDomain.half_pow_le_one
#print axioms JurisLean.Seams.UnifiedBetaDomain.hasDerivAt_betaDens
#print axioms JurisLean.Seams.UnifiedBetaDomain.hasDerivAt_oneSubTmSqrt
#print axioms JurisLean.Seams.UnifiedBetaDomain.hasDerivAt_tnSqrt
#print axioms JurisLean.Seams.UnifiedBetaDomain.leftTailFlatBoundCounterexample
#print axioms JurisLean.Seams.UnifiedBetaDomain.leftTail_aux
#print axioms JurisLean.Seams.UnifiedBetaDomain.leftTail_ge1
#print axioms JurisLean.Seams.UnifiedBetaDomain.leftTail_lt1
#print axioms JurisLean.Seams.UnifiedBetaDomain.mbound_le
#print axioms JurisLean.Seams.UnifiedBetaDomain.mixture_continuous
#print axioms JurisLean.Seams.UnifiedBetaDomain.mixture_endpoints
#print axioms JurisLean.Seams.UnifiedBetaDomain.mixture_mono
#print axioms JurisLean.Seams.UnifiedBetaDomain.mixture_quantile_unique
#print axioms JurisLean.Seams.UnifiedBetaDomain.mixture_strictMonoOn
#print axioms JurisLean.Seams.UnifiedBetaDomain.one_div_le_one_div'
#print axioms JurisLean.Seams.UnifiedBetaDomain.pi_rat_enclosure_trivial
#print axioms JurisLean.Seams.UnifiedBetaDomain.quotientWidth
#print axioms JurisLean.Seams.UnifiedBetaDomain.recursion_ibp_half
#print axioms JurisLean.Seams.UnifiedBetaDomain.recursion_ibp_nat
#print axioms JurisLean.Seams.UnifiedBetaDomain.recursion_sum
#print axioms JurisLean.Seams.UnifiedBetaDomain.rightInnerExact
#print axioms JurisLean.Seams.UnifiedBetaDomain.rightTail_aux
#print axioms JurisLean.Seams.UnifiedBetaDomain.rightTail_ge1
#print axioms JurisLean.Seams.UnifiedBetaDomain.rightTail_lt1
#print axioms JurisLean.Seams.UnifiedBetaDomain.rpow_le_Mbound
#print axioms JurisLean.Seams.UnifiedBetaDomain.rpow_neg_half_eq_inv_sqrt
#print axioms JurisLean.Seams.UnifiedBetaDomain.tailBudgetAt
#print axioms JurisLean.Seams.UnifiedCAD.buildCAD2_accepted
#print axioms JurisLean.Seams.UnifiedCAD.buildCAD2_total
#print axioms JurisLean.Seams.UnifiedCAD.checkCAD2_a
#print axioms JurisLean.Seams.UnifiedCAD.checkCAD2_ne
#print axioms JurisLean.Seams.UnifiedCAD.checkCAD2_r1
#print axioms JurisLean.Seams.UnifiedCAD.checkCAD2_r2
#print axioms JurisLean.Seams.UnifiedCAD.checkCAD2_sound
#print axioms JurisLean.Seams.UnifiedCAD.linear_two_roots_zero
#print axioms JurisLean.Seams.UnifiedCAD.quad_at_most_two_roots
#print axioms JurisLean.Seams.UnifiedCAD.quad_factors
#print axioms JurisLean.Seams.UnifiedCAD.sign_invariant_cells
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_build_accepted
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_build_none_fail_closed
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_build_total
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_proj_disk_complete
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_proj_point_sound
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_proj_sound
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_sys_proj_incomplete
#print axioms JurisLean.Seams.UnifiedCAD2.CAD2_sys_proj_sound
#print axioms JurisLean.Seams.UnifiedCADCore.AlgMeaning_subsingleton
#print axioms JurisLean.Seams.UnifiedCADCore.algEval_X2_sub_2
#print axioms JurisLean.Seams.UnifiedCADCore.algRealSqrt2_bounds
#print axioms JurisLean.Seams.UnifiedCADCore.algRealSqrt2_denote_eq
#print axioms JurisLean.Seams.UnifiedCADCore.algRealSqrt2_validity
#print axioms JurisLean.Seams.UnifiedCADCore.checkRootCert_const
#print axioms JurisLean.Seams.UnifiedCADCore.checkRootCert_const_sound
#print axioms JurisLean.Seams.UnifiedCADCore.checkRootCert_double_root
#print axioms JurisLean.Seams.UnifiedCADCore.checkRootCert_mult_exact
#print axioms JurisLean.Seams.UnifiedCADCore.checkRootCert_sound
#print axioms JurisLean.Seams.UnifiedCADCore.cmp_translation_sound
#print axioms JurisLean.Seams.UnifiedCADCore.degree_drop
#print axioms JurisLean.Seams.UnifiedCADCore.div_mul_eq_zero_iff
#print axioms JurisLean.Seams.UnifiedCADCore.div_mul_le_zero_iff
#print axioms JurisLean.Seams.UnifiedCADCore.div_mul_lt_zero_iff
#print axioms JurisLean.Seams.UnifiedCADCore.div_translation_sound
#print axioms JurisLean.Seams.UnifiedCADCore.double_root_chain
#print axioms JurisLean.Seams.UnifiedCADCore.entries_r_nodup
#print axioms JurisLean.Seams.UnifiedCADCore.eq_iff_sub_eq_zero
#print axioms JurisLean.Seams.UnifiedCADCore.eval₂_X_castSucc
#print axioms JurisLean.Seams.UnifiedCADCore.eval₂_X_last
#print axioms JurisLean.Seams.UnifiedCADCore.failed_is_not_formula_false
#print axioms JurisLean.Seams.UnifiedCADCore.isRRoot_C_smul
#print axioms JurisLean.Seams.UnifiedCADCore.isrroot_iff_IsRoot
#print axioms JurisLean.Seams.UnifiedCADCore.le_iff_sub_le_zero
#print axioms JurisLean.Seams.UnifiedCADCore.lt_iff_sub_lt_zero
#print axioms JurisLean.Seams.UnifiedCADCore.map_qToR_ne_zero
#print axioms JurisLean.Seams.UnifiedCADCore.qToR_injective
#print axioms JurisLean.Seams.UnifiedCADCore.qToR_two
#print axioms JurisLean.Seams.UnifiedCADCore.qToR_zero
#print axioms JurisLean.Seams.UnifiedCADCore.qsign_of_neg
#print axioms JurisLean.Seams.UnifiedCADCore.qsign_of_pos
#print axioms JurisLean.Seams.UnifiedCADCore.quantifier_order_matters
#print axioms JurisLean.Seams.UnifiedCADCore.rmult_exact
#print axioms JurisLean.Seams.UnifiedCADCore.sq_decomp_exists
#print axioms JurisLean.Seams.UnifiedCADCore.sqfreeGcd_dvd
#print axioms JurisLean.Seams.UnifiedCADCore.sqfreeGcd_ne_zero
#print axioms JurisLean.Seams.UnifiedCADCore.sqfree_decomp_identity
#print axioms JurisLean.Seams.UnifiedCADCore.translateAtom_sound
#print axioms JurisLean.Seams.UnifiedCADCore.translate_div_ok
#print axioms JurisLean.Seams.UnifiedCADCore.translate_sound
#print axioms JurisLean.Seams.UnifiedCADCore.translate_zero_denom_fails
#print axioms JurisLean.Seams.UnifiedCADCore.varCount_C
#print axioms JurisLean.Seams.UnifiedCADCore.varCount_double_root
#print axioms JurisLean.Seams.UnifiedCADCore.zero_poly_no_finite_root_list
#print axioms JurisLean.Seams.UnifiedCADCore.zero_poly_rejected
#print axioms JurisLean.Seams.UnifiedCADCore.zero_poly_universal_root
#print axioms JurisLean.Seams.UnifiedCalendar.PeriodSpec.baseDeadline_epoch
#print axioms JurisLean.Seams.UnifiedCalendar.PeriodSpec.baseDeadline_valid
#print axioms JurisLean.Seams.UnifiedCalendar.PeriodSpec.base_strict_order
#print axioms JurisLean.Seams.UnifiedCalendar.PeriodSpec.deadline_ge_base
#print axioms JurisLean.Seams.UnifiedCalendar.addCalDays_add
#print axioms JurisLean.Seams.UnifiedCalendar.addCalDays_comm
#print axioms JurisLean.Seams.UnifiedCalendar.addCalDays_epoch
#print axioms JurisLean.Seams.UnifiedCalendar.addCalDays_succ_eq
#print axioms JurisLean.Seams.UnifiedCalendar.addCalDays_valid
#print axioms JurisLean.Seams.UnifiedCalendar.addCalMonths_12_eq_addCalYears_1
#print axioms JurisLean.Seams.UnifiedCalendar.addCalMonths_1_epoch_ge
#print axioms JurisLean.Seams.UnifiedCalendar.addCalMonths_1_wrap_pos
#print axioms JurisLean.Seams.UnifiedCalendar.addCalMonths_valid
#print axioms JurisLean.Seams.UnifiedCalendar.addCalMonths_zero
#print axioms JurisLean.Seams.UnifiedCalendar.addCalYears_epoch_pos
#print axioms JurisLean.Seams.UnifiedCalendar.addCalYears_valid
#print axioms JurisLean.Seams.UnifiedCalendar.addCalYears_zero
#print axioms JurisLean.Seams.UnifiedCalendar.addDays_bridge
#print axioms JurisLean.Seams.UnifiedCalendar.backSchedule_none_iff
#print axioms JurisLean.Seams.UnifiedCalendar.backSchedule_some_addBack
#print axioms JurisLean.Seams.UnifiedCalendar.beforeMonth_mono_le
#print axioms JurisLean.Seams.UnifiedCalendar.beforeMonth_mono_span
#print axioms JurisLean.Seams.UnifiedCalendar.beforeMonth_one
#print axioms JurisLean.Seams.UnifiedCalendar.beforeMonth_succ
#print axioms JurisLean.Seams.UnifiedCalendar.cal_disjoint
#print axioms JurisLean.Seams.UnifiedCalendar.cal_intersection_sound
#print axioms JurisLean.Seams.UnifiedCalendar.clampDay_idem
#print axioms JurisLean.Seams.UnifiedCalendar.clampDay_le_len
#print axioms JurisLean.Seams.UnifiedCalendar.clampDay_le_self
#print axioms JurisLean.Seams.UnifiedCalendar.contains_bridge
#print axioms JurisLean.Seams.UnifiedCalendar.dayCount_bridge
#print axioms JurisLean.Seams.UnifiedCalendar.dayCount_ge_one_cal
#print axioms JurisLean.Seams.UnifiedCalendar.dayOfYear_le_yearLen
#print axioms JurisLean.Seams.UnifiedCalendar.dayOfYear_lt_of_ml
#print axioms JurisLean.Seams.UnifiedCalendar.dayOfYear_pos
#print axioms JurisLean.Seams.UnifiedCalendar.daysBeforeYear_add_ge
#print axioms JurisLean.Seams.UnifiedCalendar.daysBeforeYear_mono
#print axioms JurisLean.Seams.UnifiedCalendar.daysBeforeYear_step_ge
#print axioms JurisLean.Seams.UnifiedCalendar.daysBeforeYear_succ
#print axioms JurisLean.Seams.UnifiedCalendar.daysDiff_nonneg_iff_lex
#print axioms JurisLean.Seams.UnifiedCalendar.daysDiff_split
#print axioms JurisLean.Seams.UnifiedCalendar.epoch_le_iff_lex
#print axioms JurisLean.Seams.UnifiedCalendar.interval_in_ray_iff
#print axioms JurisLean.Seams.UnifiedCalendar.leap_mod_iff
#print axioms JurisLean.Seams.UnifiedCalendar.monthLen_ge_28
#print axioms JurisLean.Seams.UnifiedCalendar.monthLen_pos
#print axioms JurisLean.Seams.UnifiedCalendar.monthTotal_eq_yearLen
#print axioms JurisLean.Seams.UnifiedCalendar.nextBiz_displacement_bound
#print axioms JurisLean.Seams.UnifiedCalendar.nextBiz_fixpoint
#print axioms JurisLean.Seams.UnifiedCalendar.nextBiz_spec
#print axioms JurisLean.Seams.UnifiedCalendar.predDate_epoch
#print axioms JurisLean.Seams.UnifiedCalendar.predDate_valid
#print axioms JurisLean.Seams.UnifiedCalendar.pred_succ
#print axioms JurisLean.Seams.UnifiedCalendar.ray_trans
#print axioms JurisLean.Seams.UnifiedCalendar.roll_idempotent
#print axioms JurisLean.Seams.UnifiedCalendar.subCalDays_epoch
#print axioms JurisLean.Seams.UnifiedCalendar.sub_add_cancel
#print axioms JurisLean.Seams.UnifiedCalendar.succDate_epoch
#print axioms JurisLean.Seams.UnifiedCalendar.succDate_valid
#print axioms JurisLean.Seams.UnifiedCalendar.toEpochDay_inj
#print axioms JurisLean.Seams.UnifiedCalendar.witness_addCalYears_1_feb29
#print axioms JurisLean.Seams.UnifiedCalendar.witness_add_days
#print axioms JurisLean.Seams.UnifiedCalendar.witness_clamp_months
#print axioms JurisLean.Seams.UnifiedCalendar.witness_d096_d102
#print axioms JurisLean.Seams.UnifiedCalendar.witness_d099_periods
#print axioms JurisLean.Seams.UnifiedCalendar.witness_d100_back
#print axioms JurisLean.Seams.UnifiedCalendar.witness_epoch_anchors
#print axioms JurisLean.Seams.UnifiedCalendar.witness_feb_days
#print axioms JurisLean.Seams.UnifiedCalendar.witness_leap_years
#print axioms JurisLean.Seams.UnifiedCalendar.witness_q1_counts
#print axioms JurisLean.Seams.UnifiedCalendar.witness_segmentation
#print axioms JurisLean.Seams.UnifiedCalendar.witness_valid_leap_feb
#print axioms JurisLean.Seams.UnifiedCalendar.yearLen_bounds
#print axioms JurisLean.Seams.UnifiedComposition.composite_exact
#print axioms JurisLean.Seams.UnifiedComposition.deriveInputs_allEstablished_iff
#print axioms JurisLean.Seams.UnifiedComposition.established_requires_admitted_premises
#print axioms JurisLean.Seams.UnifiedComposition.nondegenerate_family
#print axioms JurisLean.Seams.UnifiedEquilExist.best_response_pure_vertex_exists
#print axioms JurisLean.Seams.UnifiedEquilExist.brCorr_closedGraph
#print axioms JurisLean.Seams.UnifiedEquilExist.brCorr_values
#print axioms JurisLean.Seams.UnifiedEquilExist.cad_equil_solution_nonempty
#print axioms JurisLean.Seams.UnifiedEquilExist.cad_output_same_equilibrium_relation
#print axioms JurisLean.Seams.UnifiedEquilExist.castProfile_inSimplex
#print axioms JurisLean.Seams.UnifiedEquilExist.castProfile_update
#print axioms JurisLean.Seams.UnifiedEquilExist.conjAll_denote
#print axioms JurisLean.Seams.UnifiedEquilExist.continuous_euR_update
#print axioms JurisLean.Seams.UnifiedEquilExist.denote_dev_atom
#print axioms JurisLean.Seams.UnifiedEquilExist.denote_nonneg_atom
#print axioms JurisLean.Seams.UnifiedEquilExist.denote_norm_atom
#print axioms JurisLean.Seams.UnifiedEquilExist.euR_cast
#print axioms JurisLean.Seams.UnifiedEquilExist.euR_dev_linear
#print axioms JurisLean.Seams.UnifiedEquilExist.euR_pureMR
#print axioms JurisLean.Seams.UnifiedEquilExist.euR_update_row_affine
#print axioms JurisLean.Seams.UnifiedEquilExist.eval2_devRowPoly
#print axioms JurisLean.Seams.UnifiedEquilExist.eval2_euDevPoly
#print axioms JurisLean.Seams.UnifiedEquilExist.eval2_euPoly
#print axioms JurisLean.Seams.UnifiedEquilExist.exists_rowOf_eq
#print axioms JurisLean.Seams.UnifiedEquilExist.finite_legal_mixed_equilibrium_exists
#print axioms JurisLean.Seams.UnifiedEquilExist.finite_legal_mixed_equilibrium_exists_of_menu
#print axioms JurisLean.Seams.UnifiedEquilExist.fixed_point_brCorr_iff_nash
#print axioms JurisLean.Seams.UnifiedEquilExist.gapmid_nash_iff_real
#print axioms JurisLean.Seams.UnifiedEquilExist.legalGame_Strategy_eq
#print axioms JurisLean.Seams.UnifiedEquilExist.legalGame_bound
#print axioms JurisLean.Seams.UnifiedEquilExist.legalGame_eu_pure
#print axioms JurisLean.Seams.UnifiedEquilExist.nashR_iff_no_pure_dev_gain
#print axioms JurisLean.Seams.UnifiedEquilExist.pmfOfRow_toReal
#print axioms JurisLean.Seams.UnifiedEquilExist.pointR_cast_eq
#print axioms JurisLean.Seams.UnifiedEquilExist.pointR_rowSimplex
#print axioms JurisLean.Seams.UnifiedEquilExist.prod_updateR_factor
#print axioms JurisLean.Seams.UnifiedEquilExist.pureMR_inSimplex
#print axioms JurisLean.Seams.UnifiedEquilExist.pureMR_rowSimplex
#print axioms JurisLean.Seams.UnifiedEquilExist.qToR_apply
#print axioms JurisLean.Seams.UnifiedEquilExist.simplexSet_compact
#print axioms JurisLean.Seams.UnifiedEquilExist.simplexSet_convex
#print axioms JurisLean.Seams.UnifiedEquilExist.simplexSet_isBounded
#print axioms JurisLean.Seams.UnifiedEquilExist.simplexSet_isClosed
#print axioms JurisLean.Seams.UnifiedEquilExist.simplexSet_nonempty
#print axioms JurisLean.Seams.UnifiedEquilExist.sum_pointR_weight
#print axioms JurisLean.Seams.UnifiedEquilExist.toRow_inSimplex
#print axioms JurisLean.Seams.UnifiedEquilExist.toRow_update
#print axioms JurisLean.Seams.UnifiedEquilExist.toRow_update_pmf
#print axioms JurisLean.Seams.UnifiedEquilExist.upstream_nash_iff
#print axioms JurisLean.Seams.UnifiedEvalLayer.anchorless_attack_rejected
#print axioms JurisLean.Seams.UnifiedEvalLayer.anchorless_attack_witness
#print axioms JurisLean.Seams.UnifiedEvalLayer.argument_undec_not_final_undetermined
#print axioms JurisLean.Seams.UnifiedEvalLayer.burden_channel_leaves_evidence_layer
#print axioms JurisLean.Seams.UnifiedEvalLayer.burden_input_leaves_argument_layer
#print axioms JurisLean.Seams.UnifiedEvalLayer.burden_input_never_flips_pos
#print axioms JurisLean.Seams.UnifiedEvalLayer.burden_input_triggers_reevaluation
#print axioms JurisLean.Seams.UnifiedEvalLayer.civil_high_burden_invariant
#print axioms JurisLean.Seams.UnifiedEvalLayer.civil_high_same_identity_exclusive
#print axioms JurisLean.Seams.UnifiedEvalLayer.covered_fragment_binary_or_need
#print axioms JurisLean.Seams.UnifiedEvalLayer.covered_fragment_witness
#print axioms JurisLean.Seams.UnifiedEvalLayer.eval_blind_to_ontic_truth
#print axioms JurisLean.Seams.UnifiedEvalLayer.eval_has_licensed_derivation
#print axioms JurisLean.Seams.UnifiedEvalLayer.finalJudgment_eq
#print axioms JurisLean.Seams.UnifiedEvalLayer.final_binary_decisions_exclusive
#print axioms JurisLean.Seams.UnifiedEvalLayer.final_binary_decisions_witness
#print axioms JurisLean.Seams.UnifiedEvalLayer.final_undetermined_iff_exhausted
#print axioms JurisLean.Seams.UnifiedEvalLayer.finalization_closed
#print axioms JurisLean.Seams.UnifiedEvalLayer.in_ext_burden_invariant
#print axioms JurisLean.Seams.UnifiedEvalLayer.legalDerives_attack_sound
#print axioms JurisLean.Seams.UnifiedEvalLayer.legalDerives_card_sound
#print axioms JurisLean.Seams.UnifiedEvalLayer.legalDerives_final_sound
#print axioms JurisLean.Seams.UnifiedEvalLayer.legalDerives_standard_sound
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_all_elements
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_card_derives
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_civil_high
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_conflict_free
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_final_established
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_in_ext
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_not_civil_high_neg
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_not_neg
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_pos
#print axioms JurisLean.Seams.UnifiedEvalLayer.n11_reason_licensed
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_gap_exhausted
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_gap_not_need
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_gap_not_neg
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_gap_not_pos
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_undet_exhausted
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_undet_need
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_undet_not_neg
#print axioms JurisLean.Seams.UnifiedEvalLayer.n12_undet_not_pos
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_covered
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_final
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_gen_truth
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_neg
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_no_card
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_no_need
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_no_standard
#print axioms JurisLean.Seams.UnifiedEvalLayer.n13_not_pos
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_after_neg
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_after_notEstablished
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_after_not_undetermined
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_before_none
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_no_need
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_not_in_ext_30
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_not_in_ext_30_after
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_not_neg_before
#print axioms JurisLean.Seams.UnifiedEvalLayer.n14_not_pos
#print axioms JurisLean.Seams.UnifiedEvalLayer.no_reasons_no_standard
#print axioms JurisLean.Seams.UnifiedEvalLayer.old_simple_form_in_fragment
#print axioms JurisLean.Seams.UnifiedEvalLayer.old_simple_form_refuted
#print axioms JurisLean.Seams.UnifiedEvalLayer.pos_outcome_burden_invariant
#print axioms JurisLean.Seams.UnifiedEvalLayer.proof_failure_not_ontic_negation
#print axioms JurisLean.Seams.UnifiedEvalLayer.standard_blocked_by_live_counter
#print axioms JurisLean.Seams.UnifiedEvalLayer.strong_counter_same_identity
#print axioms JurisLean.Seams.UnifiedEvalLayer.undetermined_witness
#print axioms JurisLean.Seams.UnifiedEvalLayer.unified_eval_layer_flagship
#print axioms JurisLean.Seams.UnifiedEvents.not_mem_removeAll
#print axioms JurisLean.Seams.UnifiedEvents.revoke_keeps_payments
#print axioms JurisLean.Seams.UnifiedEvents.runEvents_append
#print axioms JurisLean.Seams.UnifiedEvents.runEvents_exact
#print axioms JurisLean.Seams.UnifiedEvents.step_exact
#print axioms JurisLean.Seams.UnifiedEvents.step_preserves
#print axioms JurisLean.Seams.UnifiedEvents.steps_cons_inv
#print axioms JurisLean.Seams.UnifiedEvents.withdrawn_not_in_state
#print axioms JurisLean.Seams.UnifiedFinalization.allowedUnion_cons
#print axioms JurisLean.Seams.UnifiedFinalization.allowedUnion_eq_singleton_of_all
#print axioms JurisLean.Seams.UnifiedFinalization.finalize_complete
#print axioms JurisLean.Seams.UnifiedFinalization.finalize_legal
#print axioms JurisLean.Seams.UnifiedFinalization.finalize_representation_exact
#print axioms JurisLean.Seams.UnifiedFinalization.gap_is_not_undetermined_pose
#print axioms JurisLean.Seams.UnifiedFinalization.intersection_singleton_not_unique
#print axioms JurisLean.Seams.UnifiedFinalization.notReady_iff
#print axioms JurisLean.Seams.UnifiedFinalization.not_ready_yields_pending_only
#print axioms JurisLean.Seams.UnifiedFinalization.pos_negBlocked_exclusive
#print axioms JurisLean.Seams.UnifiedFinalization.pos_negBurden_exclusive
#print axioms JurisLean.Seams.UnifiedFinalization.procedural_and_substantive_incompatible
#print axioms JurisLean.Seams.UnifiedFinalization.subset_allowedUnion
#print axioms JurisLean.Seams.UnifiedFinalization.undetermined_requires_exhausted_need
#print axioms JurisLean.Seams.UnifiedFinalization.unique_allowed_iff_all_singleton
#print axioms JurisLean.Seams.UnifiedFinalization.witness_gap_is_not_undetermined_pose
#print axioms JurisLean.Seams.UnifiedFinalization.witness_not_ready
#print axioms JurisLean.Seams.UnifiedFinalization.witness_undetermined
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.adminDefectsEstablished_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.adminFinalDisposition_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.all_rules_sources_in_force
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.arbitrationStayed_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.bankruptcyAccepted_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.bankruptcyCivilStay_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.bankruptcyExecutionStay_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.carDamageLiability_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.card_atom_eq_96
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.civil_not_criminal
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.corporateVeil_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.dependentClaimFinal_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.ecoRemediationCosts_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.ecoViolationEstablished_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.execution_effect_not_correctness
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.executoryEffectKept_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.exemptionBurdenOnCarrier_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.famToFin_injective
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.family_horn_deriv_sound
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.family_prov_sound
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.fault_presumed_not_all_awarded
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.fishPrivateCompensation_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.fraudConviction_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.gEnforcementAfterExhaustion_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.guarantorStanding_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.holdOnDependentClaim_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.holdOnLoanFinal_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.inBad
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.initial_bad_disjoint
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.ipOrdinaryInfringement_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.ipPunitive_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.isModel_avoiding
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.joint_debt_fails_guarantee_stands
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loanEntitlement_ltag
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loanEntitlement_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loanEntitlement_prov
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loanFinalDecree_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loanProvSet_settlement_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loan_cited_declared
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loan_cited_nonempty
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.loan_sources_trace
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.ltagN_declared
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.ltagN_mem_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.maritimeCarrierLiability_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.matCl
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.matSrcOf_self
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.medicalAddedDamage_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.medicalFaultPresumed_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.memByRule
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.mortgageSecuredPriority_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.noComminglingProven_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.no_double_debt
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.not_in_closure_of_bad
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.overtimeClaim_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.premiseInitEnt
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.publicInterestStanding_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.remoteProfit_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.retrialAdmitted_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.rule_concl_avoid_bad
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.rule_concl_not_failureish
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.rule_horn_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.shortfall_positive
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.spousalJointDebt_not_closure
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.stayDecreeIssued_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.stayForSuccession_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.stay_coexists_with_entitlement
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.wageBankruptcyPriority_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.wageDueEstablished_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_admin_branch_open
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_completeness_ok
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_entitlement_not_finality
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_established_ok
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_forums_separate
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_joint_evaluation
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_model
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_not_established_ok
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_pending_ok
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_procedural_ok
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_shortfall_ok
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.witness_stages_not_shared
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.xDamageCompensation_mem
#print axioms JurisLean.Seams.UnifiedFourteenFamilies.xReturnDue_mem
#print axioms JurisLean.Seams.UnifiedGuards.atom_eq_iff
#print axioms JurisLean.Seams.UnifiedGuards.atom_eq_of_scope_change
#print axioms JurisLean.Seams.UnifiedGuards.atom_mem_perimeter_iff
#print axioms JurisLean.Seams.UnifiedGuards.atom_ne_of_inst_ne
#print axioms JurisLean.Seams.UnifiedGuards.atom_ne_of_kind_ne
#print axioms JurisLean.Seams.UnifiedGuards.atom_ne_of_slot_ne
#print axioms JurisLean.Seams.UnifiedGuards.atom_scope_free
#print axioms JurisLean.Seams.UnifiedGuards.attackOfGuardKind_injective
#print axioms JurisLean.Seams.UnifiedGuards.exception_vs_authority_atoms_differ
#print axioms JurisLean.Seams.UnifiedGuards.foreign_guard_not_in_perimeter
#print axioms JurisLean.Seams.UnifiedGuards.foreign_slot_fails_own_instance
#print axioms JurisLean.Seams.UnifiedGuards.guardKindName_injective
#print axioms JurisLean.Seams.UnifiedGuards.guardKindName_mem
#print axioms JurisLean.Seams.UnifiedGuards.guard_fires_only_own_kind
#print axioms JurisLean.Seams.UnifiedGuards.own_guard_atom_mem_perimeter
#print axioms JurisLean.Seams.UnifiedGuards.scope_change_keeps_concrete_atom
#print axioms JurisLean.Seams.UnifiedGuards.slot_names_distinguish_atoms
#print axioms JurisLean.Seams.UnifiedHornIT.chainMass_nonneg
#print axioms JurisLean.Seams.UnifiedHornIT.chain_marginal
#print axioms JurisLean.Seams.UnifiedHornIT.closure_mem_hprov
#print axioms JurisLean.Seams.UnifiedHornIT.hprovN_mem_closure
#print axioms JurisLean.Seams.UnifiedHornIT.hprovN_prov_sound
#print axioms JurisLean.Seams.UnifiedHornIT.hprov_iff_closure
#print axioms JurisLean.Seams.UnifiedHornIT.iter_mem_hprovN
#print axioms JurisLean.Seams.UnifiedHornIT.pathMass_init_total
#print axioms JurisLean.Seams.UnifiedHornIT.pathMass_marginal
#print axioms JurisLean.Seams.UnifiedHornIT.pathMass_nonneg
#print axioms JurisLean.Seams.UnifiedInstance.F_eq_args_of_attacks_empty
#print axioms JurisLean.Seams.UnifiedInstance.aafM_args_has_two_distinct
#print axioms JurisLean.Seams.UnifiedInstance.aafM_attacks_eq_empty
#print axioms JurisLean.Seams.UnifiedInstance.atomM_entailed
#print axioms JurisLean.Seams.UnifiedInstance.attackers_eq_empty_of_attacks_empty
#print axioms JurisLean.Seams.UnifiedInstance.baseConflictFree_polM
#print axioms JurisLean.Seams.UnifiedInstance.baseInGrounded_polM
#print axioms JurisLean.Seams.UnifiedInstance.baseSet_polM_eq_args
#print axioms JurisLean.Seams.UnifiedInstance.claimReduction_ne_noAdjustment
#print axioms JurisLean.Seams.UnifiedInstance.disputedM_is_grounded
#print axioms JurisLean.Seams.UnifiedInstance.gate_rejection_cannot_narrow_round0
#print axioms JurisLean.Seams.UnifiedInstance.grounded_eq_args_of_attacks_empty
#print axioms JurisLean.Seams.UnifiedInstance.instanceMObs_nondegenerate
#print axioms JurisLean.Seams.UnifiedInstance.instanceM_admissibleNonempty
#print axioms JurisLean.Seams.UnifiedInstance.instanceM_baseInGrounded
#print axioms JurisLean.Seams.UnifiedInstance.instanceM_collapse
#print axioms JurisLean.Seams.UnifiedInstance.instanceM_nondegenerate
#print axioms JurisLean.Seams.UnifiedInstance.instanceM_policyClosed
#print axioms JurisLean.Seams.UnifiedInstance.instanceM_satisfies_declared_fragment
#print axioms JurisLean.Seams.UnifiedInstance.iter_pos_eq_args
#print axioms JurisLean.Seams.UnifiedInstance.mem_envOld
#print axioms JurisLean.Seams.UnifiedInstance.model_equality_determines_observation
#print axioms JurisLean.Seams.UnifiedInstance.normsM_closure_eq_univ
#print axioms JurisLean.Seams.UnifiedInstance.normsM_model_class_nonempty
#print axioms JurisLean.Seams.UnifiedInstance.observation_not_determined_by_the_model
#print axioms JurisLean.Seams.UnifiedInstance.one_in_closureM
#print axioms JurisLean.Seams.UnifiedInstance.one_notin_singleton
#print axioms JurisLean.Seams.UnifiedInstance.policyClosed_polM_zero
#print axioms JurisLean.Seams.UnifiedInstance.rejected_arg_in_round0_base
#print axioms JurisLean.Seams.UnifiedInstance.ruleM_mem_rules
#print axioms JurisLean.Seams.UnifiedInstance.set01_ne_set0
#print axioms JurisLean.Seams.UnifiedInstance.set01_ne_set02
#print axioms JurisLean.Seams.UnifiedInstance.set02_ne_set0
#print axioms JurisLean.Seams.UnifiedInstance.statusObsM_faithful
#print axioms JurisLean.Seams.UnifiedInstance.statusObsM_value_suspended
#print axioms JurisLean.Seams.UnifiedInstance.statusObsM_value_unenforceable
#print axioms JurisLean.Seams.UnifiedInstance.statusObsRegister_value_any
#print axioms JurisLean.Seams.UnifiedInstance.trialDomain_not_admissible_at_singleton
#print axioms JurisLean.Seams.UnifiedInstance.two_notin_singleton
#print axioms JurisLean.Seams.UnifiedInstance.unified_model_has_closed_inhabitant
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_admissible
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_admissibleNonempty
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_admissible_unique
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_allowedSet
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_collapse
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_collapse_and_nonempty
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_kernel_is_singleton
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_ne_trialDomain
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_rebuttal_not_decisive
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_stableKernel
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_standard_not_decisive
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_support_not_decisive
#print axioms JurisLean.Seams.UnifiedInstance.verdictDomain_unique_verdict
#print axioms JurisLean.Seams.UnifiedInstance.weightM_pos
#print axioms JurisLean.Seams.UnifiedInstance.weightM_total
#print axioms JurisLean.Seams.UnifiedInstance.widening_is_conservative
#print axioms JurisLean.Seams.UnifiedInstance.zero_in_closureM
#print axioms JurisLean.Seams.UnifiedInstance.zero_mem_singleton
#print axioms JurisLean.Seams.UnifiedLegacy.legacy_projection_commutes
#print axioms JurisLean.Seams.UnifiedLegacy.no_global_behavior_equality
#print axioms JurisLean.Seams.UnifiedMasterNeedle.abs_sub_max_zero
#print axioms JurisLean.Seams.UnifiedMasterNeedle.amtPerturb_cons
#print axioms JurisLean.Seams.UnifiedMasterNeedle.beta_enclosure_expected_reading
#print axioms JurisLean.Seams.UnifiedMasterNeedle.cashTotal_append
#print axioms JurisLean.Seams.UnifiedMasterNeedle.cashTotal_payEntriesOf
#print axioms JurisLean.Seams.UnifiedMasterNeedle.conclInClosure
#print axioms JurisLean.Seams.UnifiedMasterNeedle.conclInFinalNet
#print axioms JurisLean.Seams.UnifiedMasterNeedle.dedupAux_scale_commute
#print axioms JurisLean.Seams.UnifiedMasterNeedle.dedup_scale_commute
#print axioms JurisLean.Seams.UnifiedMasterNeedle.ledger_payment_split_exchange
#print axioms JurisLean.Seams.UnifiedMasterNeedle.legalReading_perturb
#print axioms JurisLean.Seams.UnifiedMasterNeedle.lossTotal_scale
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterAllElements
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterBalance_eq
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterCardDerives
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterCivilHigh
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterFinalEstablished
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterInterim_coherent
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterLawful_0
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterLawful_1
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterLawful_eq
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterLoss_dedup_total
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterPos
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterReading_eq
#print axioms JurisLean.Seams.UnifiedMasterNeedle.masterReasonLicensed
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_allocs_rows
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_base_eu
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_beta_face
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_channel_exchange_readings
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_dev_eu
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_equil_face
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_error_propagation_chain
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_exposure_perturb_chain
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_loss_aggregation_share_exchange
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_pay_dev
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_qty_ast_carries_balance
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_static_event_correspondence
#print axioms JurisLean.Seams.UnifiedMasterNeedle.master_uReal_eq_cast
#print axioms JurisLean.Seams.UnifiedMasterNeedle.outstanding_payment_perturb
#print axioms JurisLean.Seams.UnifiedMasterNeedle.prefIntegral_perturb
#print axioms JurisLean.Seams.UnifiedMasterNeedle.qtyDenote_masterQtyAst
#print axioms JurisLean.Seams.UnifiedMasterNeedle.required_concl_mem
#print axioms JurisLean.Seams.UnifiedMasterNeedle.unified_legal_derivation_on_declared_fragment
#print axioms JurisLean.Seams.UnifiedMasterNeedle.update_pureMR
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.adminDefects_fires_iff
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.adminFinalDisposition_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.admin_branch_table
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.admin_missing_premise_check
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.allMaterialAtomList_length
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.all_rule_concl_in_closure
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.brAbsent_not_consistent
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.brAbsent_not_divergent
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.brConsistent_not_divergent
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.conclusion_blocked_of_missing_premise
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.corporateVeilPierced_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.dependentClaimFinalDecree_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.docketMatLayer_roundTrip
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.ecoRemediationCosts_ltag
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.ecoRemediationCosts_prov
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.eco_cited_nonempty
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.eco_leaf_materials_on_file
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.eco_prov_steps_named
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.eco_prov_trace
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.eco_sources_declared
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.failureish_model
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.failureish_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranchOf_eq_absent_iff
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranchOf_eq_consistent_iff
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranchOf_eq_divergent_iff
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranch_fullDocket_all_consistent
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranch_partition
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranch_partition_and_exclusive
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.famBranch_variant_L01_divergent
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.familyMatoms_ne_nil
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.familyWitness_mem
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.fraudConviction_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.hornLayer_separates
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.horn_ltag_consistency
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.hprovN_lands_on_table_or_fact
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.ipPunitiveDamages_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.isModel_avoiding_gen
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.joint_legal_model_exists_material
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.l01_absent_downstream
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.l01_absent_hblock_check
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.l01_absent_hdisj
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.legal_horn_instantiation_end_to_end
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.loanEntitlement_fires_iff
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.loanFinalDecree_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.loan_branch_table
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.loan_missing_premise_check
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.matEcoCostDocs_mem_ecoProvSet
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.matInitEnt
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.matLayer_separates
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.material_level_strictly_finer_than_state_level
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.medicalAddedDamageAward_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.memByRule_general
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.overtimeClaimEstablished_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.remoteProfitAward_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.rule_concl_holds_false
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.rule_concl_not_material_atom
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.rule_fires_of_materials
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.rule_horn_mem_general
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.spousalJointDebt_not_closure_any
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.stateObs_via_familyNet
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.stateOf_collapse
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.statePayload_variant_agrees
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.state_layer_collapses_variant
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.stayForSuccession_fires_iff
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.stay_missing_premise_check
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.succession_branch_table
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.variant_hblock
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.variant_hblock_check
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.variant_hdisj
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.variant_loan_not_closure
#print axioms JurisLean.Seams.UnifiedNeedlesGap05.variant_model
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.adverse_citation_is_loaded_plane
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.adverse_full_chain
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.bindKey_fresh_of_EnvWf
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.binding_resolves_to_face_record
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.buildEtaCert_accepted
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.buildEtaCert_all_segBound
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.buildEtaCert_coversDom
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.buildEtaCert_precheck
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.designated_hstab_from_segs
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.etaCert_sound
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.explicit_backflow_restores_readability
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.faceWf_precedentUpdate
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.find?_eq_some_of_unique
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.find?_eq_some_pred
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.finite_segs_never_cover_whole_space
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.inCell_of_coord_le
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.incomplete_derivation_never_adverse
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.le_coordBound
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.load_plane_consumes_binding
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.mkCellSeg_segBound
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.query_eq_some_iff_face
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.query_eq_some_iff_face_of_faceWf
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.query_new_version_readable_after_update
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.query_observable_change_on_supersession
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.query_old_version_unreadable_after_update
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.query_some_imp_face
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.read_after_write_same_plane
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.same_binding_same_plane
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.snapshot_eq_of_bindKey_eq
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.xu_admitsRadiusCert_of_segBound
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.xu_ambiguity_nonsingleton_of_cert
#print axioms JurisLean.Seams.UnifiedNeedlesGapLate.xu_nn_propagation_of_single_cell
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.actual_payment_discharge_exact_q
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.analogyA_ne_analogyB
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.analogyA_preserves
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.analogyA_rules_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.analogyB_preserves
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.analogyB_rules_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.analogy_real_maps_substantive
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.dischargeItems_ident
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.dischargeItems_nonneg
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.discharge_unique
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.eu_abs_sub_le
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.eu_dev_linear
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.eu_pureM
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.external_equilibrium_reflects_legal_nplayer
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.flow_payment_closed
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.followJudge_separates
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.follow_judge_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.nash_iff_no_pure_dev_gain
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.overpay_separate_account
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.payoff_error_yields_two_eta_equilibrium_nplayer
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.point_rowSimplex
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.prioritized_adjacent
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.pureM_inSimplex
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.pureM_rowSimplex
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.runPay_prioritized
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.runPay_sum_add_runRes
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.runPay_sum_eq_due
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.runPay_zero_all
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.runRes_nonneg
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.runRes_zero
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.statDebts_amounts_nonneg
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.statDebts_ordered
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.statDebts_readout
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.statRun_exists
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.statRun_length
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.statRun_unique
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.stepAlloc_eq_amount_of_le
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.stepAlloc_eq_min
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.stepAlloc_eq_self_of_lt
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.stepAlloc_le_amount
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.stepAlloc_le_r
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.stepAlloc_zero
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.sum_point_weight
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.three_player_mixed_nash_instance
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.three_player_not_nash_counterexample
#print axioms JurisLean.Seams.UnifiedNeedlesGapMid.update_pureM
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.applicability_matches_source_semantics
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.caseFragment_coverage
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.caseFragment_faithful
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.encode_decode
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.familyNet_roundTrip
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.finite_priority_maximal_elements_exist
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.horn_closure_semantic_iff
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.identityFragment_roundTrip
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.identity_roundtrip
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.incomparable_norms_not_forced_unique
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.joint_legal_model_exists
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.newSpecial_maximal_in_pair
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.oldGeneral_maximal_in_pair
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.oldGeneral_ne_newSpecial
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.ontic_epistemic_separation_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.power_obligation_occurrence_independent
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.representable_roundtrip
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.representation_observations_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.selected_iff_applicable
#print axioms JurisLean.Seams.UnifiedNeedlesS0S1.uniformCase_separates
#print axioms JurisLean.Seams.UnifiedNeedlesS2.analogy_preserves_judgment_under_full_conditions
#print axioms JurisLean.Seams.UnifiedNeedlesS2.argument_undec_not_final_undetermined
#print axioms JurisLean.Seams.UnifiedNeedlesS2.eval_has_licensed_derivation
#print axioms JurisLean.Seams.UnifiedNeedlesS2.final_binary_decisions_exclusive
#print axioms JurisLean.Seams.UnifiedNeedlesS2.final_binary_decisions_exclusive_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS2.final_undetermined_iff_exhausted
#print axioms JurisLean.Seams.UnifiedNeedlesS2.proof_failure_not_ontic_negation
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.betaInt_step
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.betaInt_zero_left
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.betaTwoConst_pos
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.betaTwoConst_ratio1
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.betaTwoConst_ratio2
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.beta_cdf_rat_cast
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.beta_posterior_from_likelihood
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.beta_quantile_enclosure
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.count_measure_event_exact
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.equal_rate_different_posterior
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.gridCdf_mono
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.gridCdf_mono_bounded
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.polyBeta_integral_one
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.polyBeta_moments
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.polyBeta_variance
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.rate_crossmul_iff_rat_le
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aCount_sum
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aEventCount
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aEventMass
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aEx
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aFactPos
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aHalfLt
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aMass_nonneg
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aMass_sum
#print axioms JurisLean.Seams.UnifiedNeedlesS3a.s3aPowDeriv
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.applyRule_demo_node_hit
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.applyRule_fail_closed_on_empty_basis
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.applyRule_fail_closed_on_foreign_node
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.applyRule_fail_closed_on_zero_scale
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.beta_interval_posterior_mass
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.cdfAt_mono
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.closed_band_mass_eq_cdf_diff
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.closed_mass_needs_atomfree_endpoint
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.evMass_shared_obs
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.evMass_shared_sel_obs
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.exactAmount_bridge
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.exact_amount_denotation
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.legalJoint_material_mass
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.natQR_spec
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.node_guard_is_load_bearing
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.parameter_reading_selection_enters_likelihood
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.posterior_predictive_bool_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.posterior_predictive_legal_target
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.posterior_predictive_normalizes
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.predictive_tracks_declared_channel
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDenote_add_unit_mismatch
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDenote_divFree_int_valued
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDenote_intLit
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDenote_withUnit
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDivGuard_fail_closed
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDivGuard_nonzero_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyDivGuard_zero_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.qtyMulUnit_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.roundCore_ceil_spec
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.roundCore_floor_spec
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.roundCore_near_error
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.rounding_matches_rule
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.rounding_near_signed_witnesses
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.selection_transport_from_shared_mechanism
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.shared_selection_masses_pos
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.sum_bool_split
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.unif_all_mass_pos
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.unif_sel_mass_pos
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.witnessMatMassAlt_pos
#print axioms JurisLean.Seams.UnifiedNeedlesS3b.witnessMatMass_pos
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euC_eq
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euC_eq_left_one
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euC_eq_left_zero
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euC_eq_right_one
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euC_eq_right_zero
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euR_eq
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euR_eq_left_one
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euR_eq_left_zero
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euR_eq_right_one
#print axioms JurisLean.Seams.UnifiedNeedlesS4.euR_eq_right_zero
#print axioms JurisLean.Seams.UnifiedNeedlesS4.external_equilibrium_reflects_legal
#print axioms JurisLean.Seams.UnifiedNeedlesS4.finite_legal_mixed_equilibrium_exists
#print axioms JurisLean.Seams.UnifiedNeedlesS4.half_is_mixed_nash
#print axioms JurisLean.Seams.UnifiedNeedlesS4.infoSet_eq_legal_map
#print axioms JurisLean.Seams.UnifiedNeedlesS4.infoSet_kernelPush
#print axioms JurisLean.Seams.UnifiedNeedlesS4.infoSet_retag_invariant
#print axioms JurisLean.Seams.UnifiedNeedlesS4.leafOutcomes_kernelPush
#print axioms JurisLean.Seams.UnifiedNeedlesS4.legal_outcome_law_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesS4.legal_payoff_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesS4.payoff_error_yields_two_eta_equilibrium
#print axioms JurisLean.Seams.UnifiedNeedlesS4.pennies_no_boundary_equilibrium
#print axioms JurisLean.Seams.UnifiedNeedlesS4.pennies_no_pure_profile_is_nash
#print axioms JurisLean.Seams.UnifiedNeedlesS4.two_half_sub_one
#print axioms JurisLean.Seams.UnifiedNeedlesS4.uLaw_sue_perform_one_equilibrium
#print axioms JurisLean.Seams.UnifiedNeedlesS4.uLaw_vEst_within_half
#print axioms JurisLean.Seams.UnifiedNeedlesS4.vEst_sue_perform_is_rational
#print axioms JurisLean.Seams.UnifiedNeedlesS4.witnessFlow_readout
#print axioms JurisLean.Seams.UnifiedNeedlesS4.witnessTree_readout
#print axioms JurisLean.Seams.UnifiedNeedlesS5.actual_payment_discharge_exact
#print axioms JurisLean.Seams.UnifiedNeedlesS5.confirmatory_preserves_R
#print axioms JurisLean.Seams.UnifiedNeedlesS5.debt_identity_confines_discharge
#print axioms JurisLean.Seams.UnifiedNeedlesS5.distinct_payload_effect_witness
#print axioms JurisLean.Seams.UnifiedNeedlesS5.distinct_payload_effect_witness_left
#print axioms JurisLean.Seams.UnifiedNeedlesS5.distinct_payload_effect_witness_right
#print axioms JurisLean.Seams.UnifiedNeedlesS5.formative_preserves_common_constraints
#print axioms JurisLean.Seams.UnifiedNeedlesS5.judgment_R_change_requires_formative
#print axioms JurisLean.Seams.UnifiedNeedlesS5.judgment_step_frozen_side
#print axioms JurisLean.Seams.UnifiedNeedlesS5.judgment_step_refines_frozen_T
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.actual_history_not_constrained_never_violating
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.each_event_preserves_legal_invariants
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.empirical_draft_unauthorized
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.empirical_frequency_not_binding_source
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.evidence_entering_update_out_of_scope
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.feedback_need_not_converge
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.feedback_preserves_target_model_when_conditions_hold
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.feedback_step_not_vacuous
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.finite_trace_preserves_legal_invariants
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.licensed_empirical_use_possible
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.nontrivial_legal_trace_exists
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.precedent_update_norm_structure_anchor
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.precedent_update_preserves_norm_structure
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.receipt_has_semantic_derivation
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.stat_update_conservative_for_fixed_legal_context
#print axioms JurisLean.Seams.UnifiedNeedlesS6S7.trace_concatenation_iff
#print axioms JurisLean.Seams.UnifiedNeedlesTotal.total_legacy_five_contracts
#print axioms JurisLean.Seams.UnifiedNeedlesTotal.total_precision_no_rounding
#print axioms JurisLean.Seams.UnifiedNeedlesTotal.unified_legal_derivation_on_declared_fragment
#print axioms JurisLean.Seams.UnifiedNeedlesXT.applicableAtBool_of_supersede
#print axioms JurisLean.Seams.UnifiedNeedlesXT.applyAt_left_keeps_right
#print axioms JurisLean.Seams.UnifiedNeedlesXT.applyAt_right_keeps_left
#print axioms JurisLean.Seams.UnifiedNeedlesXT.independent_events_commute
#print axioms JurisLean.Seams.UnifiedNeedlesXT.late_evidence_is_not_retro_effect
#print axioms JurisLean.Seams.UnifiedNeedlesXT.late_evidence_preserves_ontic_state
#print axioms JurisLean.Seams.UnifiedNeedlesXT.legal_time_nonanticipation
#print axioms JurisLean.Seams.UnifiedNeedlesXT.order_preserving_need_not_preserve_duration
#print axioms JurisLean.Seams.UnifiedNeedlesXT.past_applicability_without_retroactivity
#print axioms JurisLean.Seams.UnifiedNeedlesXT.retro_effect_goes_through_ontic_channel
#print axioms JurisLean.Seams.UnifiedNeedlesXT.same_slot_need_not_commute
#print axioms JurisLean.Seams.UnifiedNeedlesXT.temporal_observations_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesXT.viewEval_nonanticipation
#print axioms JurisLean.Seams.UnifiedNeedlesXU.ae_truth_not_universal_truth
#print axioms JurisLean.Seams.UnifiedNeedlesXU.ambiguous_pair_forces_nonsingleton_interval
#print axioms JurisLean.Seams.UnifiedNeedlesXU.conditioned_contamination_bound
#print axioms JurisLean.Seams.UnifiedNeedlesXU.conjunction_equals_smaller_event_under_inclusion
#print axioms JurisLean.Seams.UnifiedNeedlesXU.conjunction_probability_bounds
#print axioms JurisLean.Seams.UnifiedNeedlesXU.contamination_conditioning_degenerate
#print axioms JurisLean.Seams.UnifiedNeedlesXU.contamination_conditioning_identity
#print axioms JurisLean.Seams.UnifiedNeedlesXU.finite_positive_support_truth_bridge
#print axioms JurisLean.Seams.UnifiedNeedlesXU.nn_eta_certificate_of_relu_fragment
#print axioms JurisLean.Seams.UnifiedNeedlesXU.nn_interval_certificate_sound
#print axioms JurisLean.Seams.UnifiedNeedlesXU.nn_interval_certificate_sound_of_general_certificate
#print axioms JurisLean.Seams.UnifiedNeedlesXU.observational_ambiguity_is_not_vacuous
#print axioms JurisLean.Seams.UnifiedNeedlesXU.observational_ambiguity_preserved
#print axioms JurisLean.Seams.UnifiedNeedlesXU.reliable_interval_exists_on_ambiguous_pair
#print axioms JurisLean.Seams.UnifiedNeedlesXU.screening_leaves_contamination_ninety_nine_oh_two
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuConstRangeSum
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuGridEventMass
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuGridMassSum
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuIteAnd_le_left
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuIteAnd_le_right
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuIteLower
#print axioms JurisLean.Seams.UnifiedNeedlesXU.xuMixMassSum
#print axioms JurisLean.Seams.UnifiedNetTrajectory.bank_block
#print axioms JurisLean.Seams.UnifiedNetTrajectory.bank_block_scan
#print axioms JurisLean.Seams.UnifiedNetTrajectory.bank_initial_disjoint
#print axioms JurisLean.Seams.UnifiedNetTrajectory.bank_model
#print axioms JurisLean.Seams.UnifiedNetTrajectory.bankruptcy_partial_diff
#print axioms JurisLean.Seams.UnifiedNetTrajectory.ecoChain_ok
#print axioms JurisLean.Seams.UnifiedNetTrajectory.ecoChain_productive
#print axioms JurisLean.Seams.UnifiedNetTrajectory.ecoChain_sources
#print axioms JurisLean.Seams.UnifiedNetTrajectory.ecoChain_sources_scan
#print axioms JurisLean.Seams.UnifiedNetTrajectory.ecoChain_times
#print axioms JurisLean.Seams.UnifiedNetTrajectory.ecoViolation_partial_diff
#print axioms JurisLean.Seams.UnifiedNetTrajectory.eco_block
#print axioms JurisLean.Seams.UnifiedNetTrajectory.eco_block_scan
#print axioms JurisLean.Seams.UnifiedNetTrajectory.eco_chain_depth3
#print axioms JurisLean.Seams.UnifiedNetTrajectory.eco_initial_disjoint
#print axioms JurisLean.Seams.UnifiedNetTrajectory.eco_model
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_length
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_ok
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_productive
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_run
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_sources
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_sources_scan
#print axioms JurisLean.Seams.UnifiedNetTrajectory.fullTraj_times
#print axioms JurisLean.Seams.UnifiedNetTrajectory.full_net_trajectory_end_to_end
#print axioms JurisLean.Seams.UnifiedNetTrajectory.hnew_of
#print axioms JurisLean.Seams.UnifiedNetTrajectory.incCons2
#print axioms JurisLean.Seams.UnifiedNetTrajectory.initState_eq
#print axioms JurisLean.Seams.UnifiedNetTrajectory.initState_subset_closure
#print axioms JurisLean.Seams.UnifiedNetTrajectory.isModel_avoiding_gen
#print axioms JurisLean.Seams.UnifiedNetTrajectory.matIn
#print axioms JurisLean.Seams.UnifiedNetTrajectory.mem_addAll
#print axioms JurisLean.Seams.UnifiedNetTrajectory.net_atom_card
#print axioms JurisLean.Seams.UnifiedNetTrajectory.nontrivial_net_trajectory_exists
#print axioms JurisLean.Seams.UnifiedNetTrajectory.notMem_init_of_derived
#print axioms JurisLean.Seams.UnifiedNetTrajectory.not_in_closure_partialBank
#print axioms JurisLean.Seams.UnifiedNetTrajectory.not_in_closure_partialEco
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partialBankTraj_ok
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partialBankTraj_productive
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partialBankTraj_times
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partialEcoTraj_ok
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partialEcoTraj_productive
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partialEcoTraj_times
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partial_bank_no_traj_reaches
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partial_eco_no_traj_reaches
#print axioms JurisLean.Seams.UnifiedNetTrajectory.partial_net_trajectory_difference
#print axioms JurisLean.Seams.UnifiedNetTrajectory.premConcl
#print axioms JurisLean.Seams.UnifiedNetTrajectory.premMat
#print axioms JurisLean.Seams.UnifiedNetTrajectory.prodStep_remain_lt
#print axioms JurisLean.Seams.UnifiedNetTrajectory.prodStep_wf
#print axioms JurisLean.Seams.UnifiedNetTrajectory.productive_card_bound
#print axioms JurisLean.Seams.UnifiedNetTrajectory.pstep
#print axioms JurisLean.Seams.UnifiedNetTrajectory.remain_insert_lt
#print axioms JurisLean.Seams.UnifiedNetTrajectory.rule_horn_mem_any
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_closure
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_concl_mem
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_init_closure
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_mono
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_runNetTrace
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_split
#print axioms JurisLean.Seams.UnifiedNetTrajectory.traceOk_start_mono
#print axioms JurisLean.Seams.UnifiedNetTrajectory.trace_reaches_mem_closure
#print axioms JurisLean.Seams.UnifiedNetTrajectory.tstep
#print axioms JurisLean.Seams.UnifiedNormFlow.delegated_scope_denied_witness
#print axioms JurisLean.Seams.UnifiedNormFlow.norm_update_reselects_content
#print axioms JurisLean.Seams.UnifiedNormFlow.unauthorized_proposal_has_no_norm_effect
#print axioms JurisLean.Seams.UnifiedNormFlow.updateEnv_keeps_other_versions
#print axioms JurisLean.Seams.UnifiedPayoffChain.allCons_delta
#print axioms JurisLean.Seams.UnifiedPayoffChain.allCons_w_delta
#print axioms JurisLean.Seams.UnifiedPayoffChain.badR01_check
#print axioms JurisLean.Seams.UnifiedPayoffChain.badR19_check
#print axioms JurisLean.Seams.UnifiedPayoffChain.badR23_check
#print axioms JurisLean.Seams.UnifiedPayoffChain.cashTotal_cons
#print axioms JurisLean.Seams.UnifiedPayoffChain.cash_rewrite_propagates_to_reading
#print axioms JurisLean.Seams.UnifiedPayoffChain.conclusion_blocked_of_premise_missing
#print axioms JurisLean.Seams.UnifiedPayoffChain.costAt_cons
#print axioms JurisLean.Seams.UnifiedPayoffChain.costAt_cons_of
#print axioms JurisLean.Seams.UnifiedPayoffChain.costAt_ne_zero_witness
#print axioms JurisLean.Seams.UnifiedPayoffChain.costTotal_cons
#print axioms JurisLean.Seams.UnifiedPayoffChain.costTotal_eq_cashTotal
#print axioms JurisLean.Seams.UnifiedPayoffChain.dropped_kind_breaks_total
#print axioms JurisLean.Seams.UnifiedPayoffChain.evalAt_append_future
#print axioms JurisLean.Seams.UnifiedPayoffChain.eval_is_view_valued
#print axioms JurisLean.Seams.UnifiedPayoffChain.fires_when_premises_occur
#print axioms JurisLean.Seams.UnifiedPayoffChain.flipTags_preserves_costs
#print axioms JurisLean.Seams.UnifiedPayoffChain.foldr_add_distrib
#print axioms JurisLean.Seams.UnifiedPayoffChain.foldr_w_distrib
#print axioms JurisLean.Seams.UnifiedPayoffChain.future_only_no_firing
#print axioms JurisLean.Seams.UnifiedPayoffChain.late_material_blocked_before_cut
#print axioms JurisLean.Seams.UnifiedPayoffChain.lawDocket_append_future
#print axioms JurisLean.Seams.UnifiedPayoffChain.lawDocket_is_view
#print axioms JurisLean.Seams.UnifiedPayoffChain.lawView_append_future
#print axioms JurisLean.Seams.UnifiedPayoffChain.lawView_cons
#print axioms JurisLean.Seams.UnifiedPayoffChain.lawView_idem
#print axioms JurisLean.Seams.UnifiedPayoffChain.legal_payoff_preserved
#print axioms JurisLean.Seams.UnifiedPayoffChain.legal_reading_cons_covariance
#print axioms JurisLean.Seams.UnifiedPayoffChain.legal_reading_single_kind_reflection
#print axioms JurisLean.Seams.UnifiedPayoffChain.legal_time_nonanticipation
#print axioms JurisLean.Seams.UnifiedPayoffChain.materialHolds_of_not_material
#print axioms JurisLean.Seams.UnifiedPayoffChain.materialHolds_via_view
#print axioms JurisLean.Seams.UnifiedPayoffChain.net_aggregation_swallows_gross
#print axioms JurisLean.Seams.UnifiedPayoffChain.occursBy_append_future
#print axioms JurisLean.Seams.UnifiedPayoffChain.occursBy_of_all_future
#print axioms JurisLean.Seams.UnifiedPayoffChain.old_status_congruence_and_independent_cash
#print axioms JurisLean.Seams.UnifiedPayoffChain.prefIntegral_congr
#print axioms JurisLean.Seams.UnifiedPayoffChain.prefIntegral_cons
#print axioms JurisLean.Seams.UnifiedPayoffChain.r01_blocked_when_contract_missing
#print axioms JurisLean.Seams.UnifiedPayoffChain.r01_eval_nonanticipating
#print axioms JurisLean.Seams.UnifiedPayoffChain.r01_fires_witness
#print axioms JurisLean.Seams.UnifiedPayoffChain.r01_premises_material
#print axioms JurisLean.Seams.UnifiedPayoffChain.r01_use_point
#print axioms JurisLean.Seams.UnifiedPayoffChain.r19_blocked_when_death_missing
#print axioms JurisLean.Seams.UnifiedPayoffChain.r19_eval_nonanticipating
#print axioms JurisLean.Seams.UnifiedPayoffChain.r19_fires_witness
#print axioms JurisLean.Seams.UnifiedPayoffChain.r19_premises_material
#print axioms JurisLean.Seams.UnifiedPayoffChain.r19_use_point
#print axioms JurisLean.Seams.UnifiedPayoffChain.r23_blocked_when_penalty_missing
#print axioms JurisLean.Seams.UnifiedPayoffChain.r23_eval_nonanticipating
#print axioms JurisLean.Seams.UnifiedPayoffChain.r23_fires_witness
#print axioms JurisLean.Seams.UnifiedPayoffChain.r23_premises_material
#print axioms JurisLean.Seams.UnifiedPayoffChain.r23_use_point
#print axioms JurisLean.Seams.UnifiedPayoffChain.reading_layer_docket_blind
#print axioms JurisLean.Seams.UnifiedPayoffChain.reflection_fails_at_zero_weight
#print axioms JurisLean.Seams.UnifiedPayoffChain.statusIntegral_eq_payoff
#print axioms JurisLean.Seams.UnifiedPayoffChain.status_projection_drops_cash
#print axioms JurisLean.Seams.UnifiedPayoffChain.wit_reads
#print axioms JurisLean.Seams.UnifiedPayoffChain.witness_firing_future_blind
#print axioms JurisLean.Seams.UnifiedPayoffChain.witness_readouts
#print axioms JurisLean.Seams.UnifiedPerformance.allocated_not_double_counted
#print axioms JurisLean.Seams.UnifiedPerformance.confirmatory_preserves_ontic_state
#print axioms JurisLean.Seams.UnifiedPerformance.double_spend_rejected
#print axioms JurisLean.Seams.UnifiedPerformance.gross_can_exceed
#print axioms JurisLean.Seams.UnifiedPerformance.outstanding_conservation
#print axioms JurisLean.Seams.UnifiedPerformance.outstanding_nonneg
#print axioms JurisLean.Seams.UnifiedPerformance.same_excess_different_restitution
#print axioms JurisLean.Seams.UnifiedPerformance.sanction_reads_derived_basis
#print axioms JurisLean.Seams.UnifiedPerformance.sanction_trigger_iff
#print axioms JurisLean.Seams.UnifiedQuantLedger.FaultOK_scale
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.Cont_add
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.Cont_refl
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.Cont_scale
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.Cont_trans
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.eq_of_lo_hi
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.scale_assoc
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.scale_distrib
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vadd_assoc
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vadd_comm
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vinter_contained
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vinter_none_disjoint
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vinter_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vneg_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vscale_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.QIv.vsub_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.allocsOf_eq_waterfall
#print axioms JurisLean.Seams.UnifiedQuantLedger.allocsOf_mem_nonneg
#print axioms JurisLean.Seams.UnifiedQuantLedger.allocsOf_sum_le
#print axioms JurisLean.Seams.UnifiedQuantLedger.causeTimesLoss_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.clamp_clamp
#print axioms JurisLean.Seams.UnifiedQuantLedger.compound_ge_simple
#print axioms JurisLean.Seams.UnifiedQuantLedger.compound_two_periods
#print axioms JurisLean.Seams.UnifiedQuantLedger.correlation_not_imputation
#print axioms JurisLean.Seams.UnifiedQuantLedger.cross_scenario_mix_rejected
#print axioms JurisLean.Seams.UnifiedQuantLedger.dedupAux_spec
#print axioms JurisLean.Seams.UnifiedQuantLedger.dedupFirst_id_of_nodup
#print axioms JurisLean.Seams.UnifiedQuantLedger.dedupFirst_keys_nodup
#print axioms JurisLean.Seams.UnifiedQuantLedger.dedup_sum_le
#print axioms JurisLean.Seams.UnifiedQuantLedger.delivery_repayment_separate_readout
#print axioms JurisLean.Seams.UnifiedQuantLedger.demoLedger_nonneg
#print axioms JurisLean.Seams.UnifiedQuantLedger.demoLedger_ordered
#print axioms JurisLean.Seams.UnifiedQuantLedger.demoLedger_readout
#print axioms JurisLean.Seams.UnifiedQuantLedger.discharged_iff_paid_covered
#print axioms JurisLean.Seams.UnifiedQuantLedger.distribute_conserve
#print axioms JurisLean.Seams.UnifiedQuantLedger.distribute_priority
#print axioms JurisLean.Seams.UnifiedQuantLedger.duplicate_payment_rejected
#print axioms JurisLean.Seams.UnifiedQuantLedger.goodShares_legal
#print axioms JurisLean.Seams.UnifiedQuantLedger.income_not_impossible
#print axioms JurisLean.Seams.UnifiedQuantLedger.interval_readout
#print axioms JurisLean.Seams.UnifiedQuantLedger.invoice_appraisal_single_count
#print axioms JurisLean.Seams.UnifiedQuantLedger.invoice_double_count_prevented
#print axioms JurisLean.Seams.UnifiedQuantLedger.joint_double_full_violates
#print axioms JurisLean.Seams.UnifiedQuantLedger.joint_external_not_share_reduced
#print axioms JurisLean.Seams.UnifiedQuantLedger.monetary_total_blind_spot
#print axioms JurisLean.Seams.UnifiedQuantLedger.no_blanket_invalidation
#print axioms JurisLean.Seams.UnifiedQuantLedger.no_resp_zero_share
#print axioms JurisLean.Seams.UnifiedQuantLedger.nonmonetary_no_amount
#print axioms JurisLean.Seams.UnifiedQuantLedger.outstanding_afterPay_clamp
#print axioms JurisLean.Seams.UnifiedQuantLedger.outstanding_loanLedger
#print axioms JurisLean.Seams.UnifiedQuantLedger.outstanding_nonneg
#print axioms JurisLean.Seams.UnifiedQuantLedger.pays_sum_base
#print axioms JurisLean.Seams.UnifiedQuantLedger.recourse_pool_balanced
#print axioms JurisLean.Seams.UnifiedQuantLedger.same_witness_consistent
#print axioms JurisLean.Seams.UnifiedQuantLedger.segInterest_nonneg
#print axioms JurisLean.Seams.UnifiedQuantLedger.segInterest_zero_days
#print axioms JurisLean.Seams.UnifiedQuantLedger.seg_split
#print axioms JurisLean.Seams.UnifiedQuantLedger.self_quoted_not_supported
#print axioms JurisLean.Seams.UnifiedQuantLedger.signing_not_mortgage_established
#print axioms JurisLean.Seams.UnifiedQuantLedger.signing_not_pledge_established
#print axioms JurisLean.Seams.UnifiedQuantLedger.small_share_mask_rejected
#print axioms JurisLean.Seams.UnifiedQuantLedger.stacking_not_default
#print axioms JurisLean.Seams.UnifiedQuantLedger.sum_filter_partition
#print axioms JurisLean.Seams.UnifiedQuantLedger.supp_unfold
#print axioms JurisLean.Seams.UnifiedQuantLedger.supp_zero_when_primary_covers
#print axioms JurisLean.Seams.UnifiedQuantLedger.tAdd_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.tScale_sound
#print axioms JurisLean.Seams.UnifiedQuantLedger.termInterest_indep
#print axioms JurisLean.Seams.UnifiedQuantLedger.unknown_kept_in_residual
#print axioms JurisLean.Seams.UnifiedQuantLedger.unmatched_partition
#print axioms JurisLean.Seams.UnifiedQuantLedger.unsourced_not_admitted
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.bern_cdfEnc_valid
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.bern_full_chain
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.certFound_both_iff
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.certFound_left_iff
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.certFound_right_iff
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.certifies_of_certFound
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.cmpEnc_lt_iff
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.coarse_update_deletes_quantile
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirConsN_succ
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirConsN_zero
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirCons_succ
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirCons_zero
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_both_fst
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_both_snd
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_invariant
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_left_fst
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_left_snd
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_right_fst
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_right_snd
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.dirUpdate_width
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.exists_run_from
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.full_chain
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.hi_below_eventually
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.lo_above_eventually
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.mixture_full_chain
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.narrow_quantile_mem
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateauCdf_continuous
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateauCdf_flat
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateauCdf_not_strictMonoOn
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateauCdf_one
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateauCdf_zero
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateau_delta_zero
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateau_no_strict_certificate
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateau_out_of_domain
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.plateau_quantile_not_unique
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.refN_keeps
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.refN_widthQ
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.refN_width_real
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.round_discovery
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.round_gap_analysis
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.runState_cons
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.runState_zero
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.stateOk_quantile_mem
#print axioms JurisLean.Seams.UnifiedQuantileNarrow.strictMonoOn_lt_of_lt
#print axioms JurisLean.Seams.UnifiedQuantities.drop_sum_le_sum
#print axioms JurisLean.Seams.UnifiedQuantities.joint_overallocation_excluded
#print axioms JurisLean.Seams.UnifiedQuantities.remainingAfter_cons
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_cons
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_depends_on_debt
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_depends_on_payment
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_head_full_of_tail_positive
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_homogeneous
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_mem_nonneg
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_t25_prefix
#print axioms JurisLean.Seams.UnifiedQuantities.waterfall_zero
#print axioms JurisLean.Seams.UnifiedSemantics.abc_A_alone_unstable
#print axioms JurisLean.Seams.UnifiedSemantics.abc_stable_AC
#print axioms JurisLean.Seams.UnifiedSemantics.enumerateStable_mem_subset
#print axioms JurisLean.Seams.UnifiedSemantics.escalation_only_has_no_stable_selection
#print axioms JurisLean.Seams.UnifiedSemantics.isolated_in_every_stable_selection
#print axioms JurisLean.Seams.UnifiedSemantics.mem_enumerateStable_iff
#print axioms JurisLean.Seams.UnifiedSummary.delta_conc
#print axioms JurisLean.Seams.UnifiedSummary.delta_last_defeasible
#print axioms JurisLean.Seams.UnifiedSummary.delta_last_strict
#print axioms JurisLean.Seams.UnifiedSummary.delta_sites
#print axioms JurisLean.Seams.UnifiedSummary.exempt_site_free
#print axioms JurisLean.Seams.UnifiedSummary.leaf_last_empty
#print axioms JurisLean.Seams.UnifiedSummary.leaf_site_mem
#print axioms JurisLean.Seams.UnifiedSummary.own_site_typed
#print axioms JurisLean.Seams.UnifiedSummary.saturatedN_into_closed
#print axioms JurisLean.Seams.UnifiedSummary.saturatedN_witness
#print axioms JurisLean.Seams.UnifiedSummary.saturated_witness
#print axioms JurisLean.Seams.UnifiedSummary.summarize_conc
#print axioms JurisLean.Seams.UnifiedSummary.summarize_leafExempt
#print axioms JurisLean.Seams.UnifiedSummary.summarize_leafOrd
#print axioms JurisLean.Seams.UnifiedSummary.summarize_node_iff
#print axioms JurisLean.Seams.UnifiedSummary.summarize_node_of
#print axioms JurisLean.Seams.UnifiedSummary.summs_accumulate
#print axioms JurisLean.Seams.UnifiedSummary.summs_cons_iff
#print axioms JurisLean.Seams.UnifiedSummary.summs_cons_of
#print axioms JurisLean.Seams.UnifiedSummary.summs_nil
#print axioms JurisLean.Seams.UnifiedTrajectory.compProd_projection
#print axioms JurisLean.Seams.UnifiedTrajectory.condDistrib_boundary
#print axioms JurisLean.Seams.UnifiedTrajectory.condDistrib_boundary_stateFull
#print axioms JurisLean.Seams.UnifiedTrajectory.condDistrib_boundary_stateP
#print axioms JurisLean.Seams.UnifiedTrajectory.disc_standardBorel
#print axioms JurisLean.Seams.UnifiedTrajectory.disc_target_satisfies
#print axioms JurisLean.Seams.UnifiedTrajectory.enc_injective
#print axioms JurisLean.Seams.UnifiedTrajectory.isProbabilityMeasure_weightedDirac
#print axioms JurisLean.Seams.UnifiedTrajectory.legalChain_row_probability
#print axioms JurisLean.Seams.UnifiedTrajectory.legal_prefix_joint
#print axioms JurisLean.Seams.UnifiedTrajectory.legal_prefix_projection
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_discSucc
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_next
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_nextP
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_obs
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_paramStep
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_policy
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_policy_apply
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_step
#print axioms JurisLean.Seams.UnifiedTrajectory.measurable_stepOn
#print axioms JurisLean.Seams.UnifiedTrajectory.nonempty_empty_target
#print axioms JurisLean.Seams.UnifiedTrajectory.param_standardBorel
#print axioms JurisLean.Seams.UnifiedTrajectory.param_target_satisfies
#print axioms JurisLean.Seams.UnifiedTrajectory.prefix_iterate_compose
#print axioms JurisLean.Seams.UnifiedTrajectory.stateP_standardBorel
#print axioms JurisLean.Seams.UnifiedTrajectory.traj_markov_property
#print axioms JurisLean.Seams.UnifiedTrajectory.traj_prefix_value
#print axioms JurisLean.Seams.UnifiedTrajectory.traj_unique_prefix
#print axioms JurisLean.Seams.UnifiedUtility.case_regret_bound
#print axioms JurisLean.Seams.UnifiedUtility.equilibrium_does_not_assert_occurrence
#print axioms JurisLean.Seams.UnifiedUtility.maxQ_le
#print axioms JurisLean.Seams.UnifiedUtility.pennies_all_playable
#print axioms JurisLean.Seams.UnifiedUtility.pennies_menu_full
#print axioms JurisLean.Seams.UnifiedUtility.pennies_no_pure_nash
#print axioms JurisLean.Seams.UnifiedUtility.utility_factorization_through_consequences
#print axioms JurisLean.Seams.UnifiedUtility.utility_invariant_under_display_rename
#print axioms JurisLean.Seams.UnifiedW4Behavior.backflow_chain_general
#print axioms JurisLean.Seams.UnifiedW4Behavior.backflow_chain_witness
#print axioms JurisLean.Seams.UnifiedW4Behavior.compliance_dominance
#print axioms JurisLean.Seams.UnifiedW4Behavior.decVal_nine
#print axioms JurisLean.Seams.UnifiedW4Behavior.decVal_one_fifth
#print axioms JurisLean.Seams.UnifiedW4Behavior.deterrence_can_fail
#print axioms JurisLean.Seams.UnifiedW4Behavior.event_changes_observation
#print axioms JurisLean.Seams.UnifiedW4Behavior.evidence_value_nonmonotone
#print axioms JurisLean.Seams.UnifiedW4Behavior.gross_voi_nonneg
#print axioms JurisLean.Seams.UnifiedW4Behavior.le_vmax_left
#print axioms JurisLean.Seams.UnifiedW4Behavior.le_vmax_right
#print axioms JurisLean.Seams.UnifiedW4Behavior.le_vmin
#print axioms JurisLean.Seams.UnifiedW4Behavior.mem_le_listMax
#print axioms JurisLean.Seams.UnifiedW4Behavior.net_voi_can_be_negative
#print axioms JurisLean.Seams.UnifiedW4Behavior.paretoB_iff
#print axioms JurisLean.Seams.UnifiedW4Behavior.projection_functional
#print axioms JurisLean.Seams.UnifiedW4Behavior.projection_separation
#print axioms JurisLean.Seams.UnifiedW4Behavior.rectVal_lt_sharedVal
#print axioms JurisLean.Seams.UnifiedW4Behavior.rectVal_zero
#print axioms JurisLean.Seams.UnifiedW4Behavior.robust_intersects
#print axioms JurisLean.Seams.UnifiedW4Behavior.robust_shared_threshold
#print axioms JurisLean.Seams.UnifiedW4Behavior.same_obs_same_eval
#print axioms JurisLean.Seams.UnifiedW4Behavior.shared_theta_not_rectangular
#print axioms JurisLean.Seams.UnifiedW4Behavior.shared_total_identity
#print axioms JurisLean.Seams.UnifiedW4Behavior.shared_val_one
#print axioms JurisLean.Seams.UnifiedW4Behavior.snell_policy_achieves
#print axioms JurisLean.Seams.UnifiedW4Behavior.stopPayoff_le_snell
#print axioms JurisLean.Seams.UnifiedW4Behavior.strong_deterrence_dominates
#print axioms JurisLean.Seams.UnifiedW4Behavior.strong_deterrence_values
#print axioms JurisLean.Seams.UnifiedW4Behavior.t116_argmax_not_unique
#print axioms JurisLean.Seams.UnifiedW4Behavior.t116_both_argmax
#print axioms JurisLean.Seams.UnifiedW4Behavior.t116_ir_can_be_empty
#print axioms JurisLean.Seams.UnifiedW4Behavior.t116_paretoB_readings
#print axioms JurisLean.Seams.UnifiedW4Behavior.unauthorized_keeps_rule
#print axioms JurisLean.Seams.UnifiedW4Behavior.unauthorized_no_flip
#print axioms JurisLean.Seams.UnifiedW4Behavior.vmax_le
#print axioms JurisLean.Seams.UnifiedW4Behavior.vmin_le_left
#print axioms JurisLean.Seams.UnifiedW4Behavior.vmin_le_right
#print axioms JurisLean.Seams.UnifiedW4Behavior.w4_behavior_flagship
#print axioms JurisLean.Seams.UnifiedW4Behavior.wsum_max_is_pareto
#print axioms JurisLean.Seams.UnifiedW4Behavior.wsum_max_passes_paretoB
#print axioms JurisLean.Seams.UnifiedW4Deviation.comparable_refs_admitted
#print axioms JurisLean.Seams.UnifiedW4Deviation.comparisonGateB_iff
#print axioms JurisLean.Seams.UnifiedW4Deviation.comparison_accepts_named_assumptions
#print axioms JurisLean.Seams.UnifiedW4Deviation.comparison_requires_named_assumptions
#print axioms JurisLean.Seams.UnifiedW4Deviation.dHaus_symm
#print axioms JurisLean.Seams.UnifiedW4Deviation.devMaxList_ge_of_mem
#print axioms JurisLean.Seams.UnifiedW4Deviation.devMaxList_le_of_forall
#print axioms JurisLean.Seams.UnifiedW4Deviation.devMinList_le_of_mem
#print axioms JurisLean.Seams.UnifiedW4Deviation.devMinList_mem
#print axioms JurisLean.Seams.UnifiedW4Deviation.devMinList_nonneg
#print axioms JurisLean.Seams.UnifiedW4Deviation.devOf_attained
#print axioms JurisLean.Seams.UnifiedW4Deviation.devOf_le_add_devOf
#print axioms JurisLean.Seams.UnifiedW4Deviation.devOf_le_of_mem
#print axioms JurisLean.Seams.UnifiedW4Deviation.devOf_lipschitz
#print axioms JurisLean.Seams.UnifiedW4Deviation.devOf_nonneg
#print axioms JurisLean.Seams.UnifiedW4Deviation.devReadingOkB_iff
#print axioms JurisLean.Seams.UnifiedW4Deviation.dev_kind_exhaustive
#print axioms JurisLean.Seams.UnifiedW4Deviation.dev_set_change_bound
#print axioms JurisLean.Seams.UnifiedW4Deviation.dev_triangle
#print axioms JurisLean.Seams.UnifiedW4Deviation.empty_ref_no_baseline
#print axioms JurisLean.Seams.UnifiedW4Deviation.hausdorff_shift_bound
#print axioms JurisLean.Seams.UnifiedW4Deviation.incomparable_refs_rejected
#print axioms JurisLean.Seams.UnifiedW4Deviation.propensity_unit_interval
#print axioms JurisLean.Seams.UnifiedW4Deviation.record_adoptable_matches
#print axioms JurisLean.Seams.UnifiedW4Deviation.record_rule_faithful
#print axioms JurisLean.Seams.UnifiedW4Deviation.reflow_accepted_appends
#print axioms JurisLean.Seams.UnifiedW4Deviation.reflow_accepts_authorized_in_window
#print axioms JurisLean.Seams.UnifiedW4Deviation.reflow_rejected_keeps_log
#print axioms JurisLean.Seams.UnifiedW4Deviation.reflow_rejects_out_of_window
#print axioms JurisLean.Seams.UnifiedW4Deviation.reflow_rejects_unauthorized
#print axioms JurisLean.Seams.UnifiedW4Deviation.rep_gate_rejects_drift
#print axioms JurisLean.Seams.UnifiedW4Deviation.rep_log_omits_unadoptable
#print axioms JurisLean.Seams.UnifiedW4Deviation.rep_log_only_adoptable
#print axioms JurisLean.Seams.UnifiedW4Deviation.rep_log_rule_is_preimage
#print axioms JurisLean.Seams.UnifiedW4Deviation.rep_readings_match_rule_base
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_faithful_projection
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_gate_accepts_full_coverage
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_gate_rejects_drift
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_gate_rejects_unnamed_source
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_preserves_interval
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_preserves_sources
#print axioms JurisLean.Seams.UnifiedW4Deviation.report_preserves_status
#print axioms JurisLean.Seams.UnifiedW4Deviation.strat_layer_in_table
#print axioms JurisLean.Seams.UnifiedW4Deviation.strat_table_reads_obs_only
#print axioms JurisLean.Seams.UnifiedW4Deviation.strat_use_exhaustive
#print axioms JurisLean.Seams.UnifiedW4Deviation.t124_interp_consistency
#print axioms JurisLean.Seams.UnifiedW4Deviation.t125_three_ref_deviation
#print axioms JurisLean.Seams.UnifiedW4Deviation.t126_stratified_propensity
#print axioms JurisLean.Seams.UnifiedW4Deviation.t127_deviation_report_complete
#print axioms JurisLean.Seams.UnifiedW4Deviation.unauthCand_not_adoptable
#print axioms JurisLean.Seams.UnifiedW4Deviation.w4_deviation_flagship
#print axioms JurisLean.Seams.UnifiedW4Deviation.witness_hausdorff_shift_half
#print axioms JurisLean.Seams.UnifiedW4Deviation.witness_mixed_in_detectable
#print axioms JurisLean.Seams.UnifiedW4Deviation.witness_prior_not_double_used
#print axioms JurisLean.Seams.UnifiedW4Deviation.witness_unadopted_not_readable
#print axioms JurisLean.Seams.UnifiedW4Games.a0Choice_menu
#print axioms JurisLean.Seams.UnifiedW4Games.a0Choice_val
#print axioms JurisLean.Seams.UnifiedW4Games.a0_best_response
#print axioms JurisLean.Seams.UnifiedW4Games.accR0_false_iff
#print axioms JurisLean.Seams.UnifiedW4Games.accR0_iff
#print axioms JurisLean.Seams.UnifiedW4Games.accR1_false_iff
#print axioms JurisLean.Seams.UnifiedW4Games.accR1_iff
#print axioms JurisLean.Seams.UnifiedW4Games.b1Choice_menu
#print axioms JurisLean.Seams.UnifiedW4Games.b1Choice_val
#print axioms JurisLean.Seams.UnifiedW4Games.b1_best_response
#print axioms JurisLean.Seams.UnifiedW4Games.biOutcome_accept
#print axioms JurisLean.Seams.UnifiedW4Games.bi_one_step_no_gain
#print axioms JurisLean.Seams.UnifiedW4Games.bi_outcome_unique
#print axioms JurisLean.Seams.UnifiedW4Games.clip_fix_in_domain
#print axioms JurisLean.Seams.UnifiedW4Games.clip_in_domain
#print axioms JurisLean.Seams.UnifiedW4Games.composeGateB_iff
#print axioms JurisLean.Seams.UnifiedW4Games.composeGateB_rejects_foreign_facts
#print axioms JurisLean.Seams.UnifiedW4Games.consistentB_on_path_pins
#print axioms JurisLean.Seams.UnifiedW4Games.coop_threshold_iff
#print axioms JurisLean.Seams.UnifiedW4Games.dual_line_stays_normative
#print axioms JurisLean.Seams.UnifiedW4Games.empirical_outside_needs_clip
#print axioms JurisLean.Seams.UnifiedW4Games.geom_partial
#print axioms JurisLean.Seams.UnifiedW4Games.one_dev_principle
#print axioms JurisLean.Seams.UnifiedW4Games.penaltyInDomainB_fixed_of_le
#print axioms JurisLean.Seams.UnifiedW4Games.penaltyInDomainB_iff
#print axioms JurisLean.Seams.UnifiedW4Games.penalty_exhaust
#print axioms JurisLean.Seams.UnifiedW4Games.penalty_pairwise_ne
#print axioms JurisLean.Seams.UnifiedW4Games.receiver_all_continuation_no_gain
#print axioms JurisLean.Seams.UnifiedW4Games.sender_all_continuation_no_gain
#print axioms JurisLean.Seams.UnifiedW4Games.seqEqCheckB_iff
#print axioms JurisLean.Seams.UnifiedW4Games.tail_bound
#print axioms JurisLean.Seams.UnifiedW4Games.tail_bound_mul
#print axioms JurisLean.Seams.UnifiedW4Games.truncSum_congr
#print axioms JurisLean.Seams.UnifiedW4Games.truncSum_succ
#print axioms JurisLean.Seams.UnifiedW4Games.val_tail_bound
#print axioms JurisLean.Seams.UnifiedW4Games.val_telescoping
#print axioms JurisLean.Seams.UnifiedW4Games.w4_games_flagship
#print axioms JurisLean.Seams.UnifiedW4Games.witness_bargain_bi
#print axioms JurisLean.Seams.UnifiedW4Games.witness_empirical_outside_needs_clip
#print axioms JurisLean.Seams.UnifiedW4Games.witness_foreign_facts_rejected
#print axioms JurisLean.Seams.UnifiedW4Games.witness_inconsistent_mu_rejected
#print axioms JurisLean.Seams.UnifiedW4Games.witness_offpath_unnormalized_rejected
#print axioms JurisLean.Seams.UnifiedW4Games.witness_pooling_seq_eq
#print axioms JurisLean.Seams.UnifiedW4Games.witness_prevention_clipped
#print axioms JurisLean.Seams.UnifiedW4Games.witness_punish_credible
#print axioms JurisLean.Seams.UnifiedW4Games.witness_receiver_mixed_no_gain
#print axioms JurisLean.Seams.UnifiedW4Games.witness_same_source_passes
#print axioms JurisLean.Seams.UnifiedW4Games.witness_tail_bound_instance
#print axioms JurisLean.Seams.UnifiedW4Games.witness_threshold_directions
#print axioms JurisLean.Seams.UnifiedW4Interp.adoptableB_iff
#print axioms JurisLean.Seams.UnifiedW4Interp.adoption_adds_only_rule
#print axioms JurisLean.Seams.UnifiedW4Interp.branchCompatible_iff
#print axioms JurisLean.Seams.UnifiedW4Interp.branchCompatible_symmetric
#print axioms JurisLean.Seams.UnifiedW4Interp.branchEach_count
#print axioms JurisLean.Seams.UnifiedW4Interp.branch_isolation
#print axioms JurisLean.Seams.UnifiedW4Interp.constitutional_legal
#print axioms JurisLean.Seams.UnifiedW4Interp.cross_citation_not_wf
#print axioms JurisLean.Seams.UnifiedW4Interp.derivationOk_iff
#print axioms JurisLean.Seams.UnifiedW4Interp.derivation_wf_accepts
#print axioms JurisLean.Seams.UnifiedW4Interp.five_methods_exhaust
#print axioms JurisLean.Seams.UnifiedW4Interp.five_methods_pairwise_ne
#print axioms JurisLean.Seams.UnifiedW4Interp.hasPriorityB_iff
#print axioms JurisLean.Seams.UnifiedW4Interp.historical_legal
#print axioms JurisLean.Seams.UnifiedW4Interp.interpAttack_symmetric
#print axioms JurisLean.Seams.UnifiedW4Interp.literal_legal
#print axioms JurisLean.Seams.UnifiedW4Interp.method_use_not_proof_of_correctness
#print axioms JurisLean.Seams.UnifiedW4Interp.priority_wf_targets_conflict
#print axioms JurisLean.Seams.UnifiedW4Interp.rejects_foreign_premise
#print axioms JurisLean.Seams.UnifiedW4Interp.resolved_keeps_unopposed
#print axioms JurisLean.Seams.UnifiedW4Interp.resolved_omits_inferior
#print axioms JurisLean.Seams.UnifiedW4Interp.resolved_subset_of_pool
#print axioms JurisLean.Seams.UnifiedW4Interp.rule_base_omits_unadoptable
#print axioms JurisLean.Seams.UnifiedW4Interp.rule_base_only_adoptable
#print axioms JurisLean.Seams.UnifiedW4Interp.systematic_legal
#print axioms JurisLean.Seams.UnifiedW4Interp.teleological_legal
#print axioms JurisLean.Seams.UnifiedW4Interp.unauth_not_adoptable
#print axioms JurisLean.Seams.UnifiedW4Interp.unauth_rule_not_in_base
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_attack_both_ways
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_conflict
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_cross_not_wf
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_cross_rejected
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_disjoint
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_no_priority_keeps_both
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_own_accepted
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_superior_adopted
#print axioms JurisLean.Seams.UnifiedW4Interp.witness_two_branches_kept
#print axioms JurisLean.Seams.UniformContinuous.ae_truth_not_universal_truth_uniform
#print axioms JurisLean.Seams.UniformContinuous.falsity_event_eq_singleton
#print axioms JurisLean.Seams.UniformContinuous.falsity_event_volume_zero
#print axioms JurisLean.Seams.UniformContinuous.grid_mass_sum_one
#print axioms JurisLean.Seams.UniformContinuous.n_equal_Ioc_pairwise_disjoint
#print axioms JurisLean.Seams.UniformContinuous.rational_grid_atom_vs_lebesgue_no_atoms
#print axioms JurisLean.Seams.UniformContinuous.truth_event_eq_Ioc
#print axioms JurisLean.Seams.UniformContinuous.uniform01_is_probability
#print axioms JurisLean.Seams.UniformContinuous.uniform01_no_atoms
#print axioms JurisLean.Seams.UniformContinuous.uniform01_of_Icc_event
#print axioms JurisLean.Seams.UniformContinuous.uniform01_truth_event
#print axioms JurisLean.Seams.UniformContinuous.uniform_event_split
#print axioms JurisLean.Seams.UniformContinuous.uniform_prob_Icc_event
#print axioms JurisLean.Seams.UniformContinuous.uniform_prob_Ioc_event
#print axioms JurisLean.Seams.UniformContinuous.uniform_prob_Ioo_event
#print axioms JurisLean.Seams.UniformContinuous.unit_interval_inter_Icc
#print axioms JurisLean.Seams.UniformContinuous.unit_interval_inter_Ioc
#print axioms JurisLean.Seams.UniformContinuous.unit_interval_inter_Ioo
#print axioms JurisLean.Seams.UniformContinuous.volume_Ioc_nth_cell
#print axioms JurisLean.Seams.UniformContinuous.volume_disjoint_Ioc_pair
#print axioms JurisLean.Seams.UniformContinuous.volume_finite_disjoint_Ioc
#print axioms JurisLean.Seams.UniformContinuous.volume_n_equal_Ioc_partition
#print axioms JurisLean.Seams.UniformContinuous.volume_point_in_unit_interval
#print axioms JurisLean.Seams.UniformContinuous.volume_unit_interval
#print axioms JurisLean.Seams.bridge_distinguishes_two_statuses
#print axioms JurisLean.Seams.bridge_not_injective_at_dismissed
#print axioms JurisLean.Seams.bridge_partial_inverse_established
#print axioms JurisLean.Seams.bridge_partial_inverse_suspended
#print axioms JurisLean.Seams.bridge_shared_legal_status_point
#print axioms JurisLean.Seams.unified_claim_is_not_general
#print axioms JurisLean.Seams.unified_model_is_not_vacuous

/-! Generated boundary-carrier audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms JurisLean.all_clean_inputs_clean_output
#print axioms JurisLean.authority_strictly_ordered
#print axioms JurisLean.consensus_does_not_escalate
#print axioms JurisLean.escalation_requires_rank_increase
#print axioms JurisLean.human_review_not_formal_input
#print axioms JurisLean.join_clean_clean
#print axioms JurisLean.join_with_tainted_is_tainted
#print axioms JurisLean.majority_cannot_clean
#print axioms JurisLean.no_auto_escalation
#print axioms JurisLean.proposal_cannot_issue_attestation
#print axioms JurisLean.proposal_cannot_issue_certificate
#print axioms JurisLean.proposal_cannot_issue_decision_status
#print axioms JurisLean.repetition_does_not_clean
#print axioms JurisLean.skipping_receipt_invalid
#print axioms JurisLean.stage_preserves_taint
#print axioms JurisLean.tainted_input_taints_collection
#print axioms JurisLean.tainted_not_promoted_to_clean
#print axioms JurisLean.valid_receipt_strict_step

/-! Generated external-port audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms ConvolutionDegreeBound.conv_left_comm_mul
#print axioms ConvolutionDegreeBound.exists_uniform_degree_bound
#print axioms ConvolutionIteratedDeriv.iteratedDeriv_convolution_left
#print axioms ConvolutionPolynomial.convolutionExists_left_mul
#print axioms ConvolutionPolynomial.convolutionExists_right_mul
#print axioms ConvolutionPolynomial.convolution_comm_mul
#print axioms ConvolutionPolynomial.monomial_conv_isPoly
#print axioms ConvolutionPolynomial.natDegree_poly_conv_eq
#print axioms ConvolutionPolynomial.poly_conv_isPoly
#print axioms EFG.DecisionNodeIn_chance_inv
#print axioms EFG.DecisionNodeIn_decision_inv
#print axioms EFG.DecisionNodeIn_terminal_false
#print axioms EFG.IsPerfectInfo_subtree
#print axioms EFG.PerfectRecall_single_infoSet
#print axioms EFG.PerfectRecall_terminal
#print axioms EFG.ReachBy.action
#print axioms EFG.ReachBy.chance
#print axioms EFG.ReachBy.here
#print axioms EFG.ReachBy_append
#print axioms EFG.ReachBy_chance_inv'
#print axioms EFG.ReachBy_decision_inv
#print axioms EFG.ReachBy_split
#print axioms EFG.ReachBy_terminal_absurd
#print axioms EFG.decisionNodeIn_of_reachBy
#print axioms EFG.decisionNodeIn_reachBy
#print axioms EFG.entryNash_isNash
#print axioms EFG.entryNash_not_spe
#print axioms EFG.entrySPE_isNash
#print axioms EFG.entrySPE_isSPE
#print axioms EFG.entry_nash_eu_p0
#print axioms EFG.entry_perfectRecall
#print axioms EFG.entry_spe_eu_p0
#print axioms EFG.evalDist_chance
#print axioms EFG.evalDist_decision
#print axioms EFG.evalDist_eq_of_agree
#print axioms EFG.evalDist_pureToBehavioral_eq_pure
#print axioms EFG.evalDist_terminal
#print axioms EFG.evalPure_decision
#print axioms EFG.evalPure_terminal
#print axioms EFG.hasNoOneShotDeviation_spe
#print axioms EFG.hasNoOneShotDeviation_spe_of_bounded
#print axioms EFG.isSubgame_root
#print axioms EFG.isSubgame_terminal
#print axioms EFG.nash_of_noOSD
#print axioms EFG.nash_of_noOSD_of_bounded
#print axioms EFG.oneShotDeviation_iff_spe_of_bounded
#print axioms EFG.perfectInfo_implies_perfectRecall
#print axioms EFG.perfectInfo_isSubgame_decision
#print axioms EFG.perfectInfo_root_not_in_subtree
#print axioms EFG.playerHistory_append
#print axioms EFG.pureToBehavioral_update
#print axioms EFG.reachBy_deterministic
#print axioms EFG.spe_hasNoOneShotDeviation
#print axioms EFG.spe_implies_isNash
#print axioms EFG.spe_implies_nash
#print axioms EFG.swap_chance_decision
#print axioms EFG.swap_chances
#print axioms EFG.swap_decisions
#print axioms EFG.terminal_isNashFor_euPref
#print axioms EFG.toStrategicKernelGame_outcomeKernel
#print axioms EFG.toStrategicKernelGame_udist
#print axioms GameTheory.GameForm.IsCorrelatedEqFor.toCoarseCorrelatedEqFor
#print axioms GameTheory.GameForm.IsDominantFor.isBestResponseFor
#print axioms GameTheory.GameForm.IsDominantFor.mono
#print axioms GameTheory.GameForm.IsDominantFor.weaklyDominatesFor
#print axioms GameTheory.GameForm.IsNashFor.mono
#print axioms GameTheory.GameForm.IsStrictNashFor.isNashFor
#print axioms GameTheory.GameForm.ParetoDominatesFor.asymm
#print axioms GameTheory.GameForm.ParetoDominatesFor.irrefl
#print axioms GameTheory.GameForm.ProtocolMap.comp_assoc
#print axioms GameTheory.GameForm.ProtocolMap.comp_id
#print axioms GameTheory.GameForm.ProtocolMap.comp_outcomeMap
#print axioms GameTheory.GameForm.ProtocolMap.comp_stratMap
#print axioms GameTheory.GameForm.ProtocolMap.id_comp
#print axioms GameTheory.GameForm.ProtocolMap.id_outcomeMap
#print axioms GameTheory.GameForm.ProtocolMap.id_stratMap
#print axioms GameTheory.GameForm.StrictlyDominatesFor.toWeaklyDominatesFor
#print axioms GameTheory.GameForm.WeaklyDominatesFor.refl
#print axioms GameTheory.GameForm.WeaklyDominatesFor.trans
#print axioms GameTheory.GameForm.constDeviateDistributionFn_pure
#print axioms GameTheory.GameForm.constantDeviationProfileFamily_deviate
#print axioms GameTheory.GameForm.correlatedOutcome_constDeviateDistributionFn_pure
#print axioms GameTheory.GameForm.correlatedOutcome_pure
#print axioms GameTheory.GameForm.deviateDistributionFn_id
#print axioms GameTheory.GameForm.deviateOutcome_same
#print axioms GameTheory.GameForm.deviateProfile_same
#print axioms GameTheory.GameForm.dominant_is_nash_for
#print axioms GameTheory.GameForm.isCoarseCorrelatedEqFor_iff
#print axioms GameTheory.GameForm.isCorrelatedEqFor_iff
#print axioms GameTheory.GameForm.isNashFor_iff
#print axioms GameTheory.GameForm.isNashFor_iff_bestResponseFor
#print axioms GameTheory.GameForm.map_Outcome
#print axioms GameTheory.GameForm.map_Strategy
#print axioms GameTheory.GameForm.map_comp
#print axioms GameTheory.GameForm.map_id
#print axioms GameTheory.GameForm.map_outcomeKernel
#print axioms GameTheory.GameForm.noProfitableDeviationFor_iff
#print axioms GameTheory.GameForm.noProfitableProfileDeviationFor_iff
#print axioms GameTheory.GameForm.product_Outcome
#print axioms GameTheory.GameForm.product_map_fst
#print axioms GameTheory.GameForm.product_map_snd
#print axioms GameTheory.GameForm.recommendationDeviationFamily_deviate
#print axioms GameTheory.GameForm.withUtility_Outcome
#print axioms GameTheory.GameForm.withUtility_Strategy
#print axioms GameTheory.GameForm.withUtility_outcomeKernel
#print axioms GameTheory.GameForm.withUtility_toGameForm
#print axioms GameTheory.GameForm.withUtility_utility
#print axioms GameTheory.KernelGame.Guarantees.mono
#print axioms GameTheory.KernelGame.IsBestResponse_iff_IsBestResponseFor_eu
#print axioms GameTheory.KernelGame.IsCoarseCorrelatedEq_iff_IsCoarseCorrelatedEqFor_eu
#print axioms GameTheory.KernelGame.IsConstantSum.eu_determined
#print axioms GameTheory.KernelGame.IsConstantSum.eu_determined_of_bounded
#print axioms GameTheory.KernelGame.IsConstantSum.nash_eu_eq
#print axioms GameTheory.KernelGame.IsConstantSum.nash_eu_eq_of_bounded
#print axioms GameTheory.KernelGame.IsConstantSum.nash_eu_sum
#print axioms GameTheory.KernelGame.IsConstantSum.nash_eu_sum_of_bounded
#print axioms GameTheory.KernelGame.IsConstantSum.socialWelfare_eq
#print axioms GameTheory.KernelGame.IsConstantSum.socialWelfare_eq_of_bounded
#print axioms GameTheory.KernelGame.IsCorrelatedEq_iff_IsCorrelatedEqFor_eu
#print axioms GameTheory.KernelGame.IsDominant.eu_ge_securityLevel
#print axioms GameTheory.KernelGame.IsDominant.eu_ge_securityLevelSup
#print axioms GameTheory.KernelGame.IsDominant_iff_IsDominantFor_eu
#print axioms GameTheory.KernelGame.IsNash_iff_IsNashFor_eu
#print axioms GameTheory.KernelGame.IsStrictDominant_iff_IsStrictDominantFor_eu
#print axioms GameTheory.KernelGame.IsStrictNash_iff_IsStrictNashFor_eu
#print axioms GameTheory.KernelGame.IsZeroSum.deviation_eu_neg
#print axioms GameTheory.KernelGame.IsZeroSum.deviation_eu_neg_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.eu_neg
#print axioms GameTheory.KernelGame.IsZeroSum.eu_neg_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.eu_nonneg_iff_nonpos
#print axioms GameTheory.KernelGame.IsZeroSum.eu_nonneg_iff_nonpos_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.isConstantSum_zero
#print axioms GameTheory.KernelGame.IsZeroSum.nash_eu_eq
#print axioms GameTheory.KernelGame.IsZeroSum.nash_eu_eq_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.nash_eu_sum_zero
#print axioms GameTheory.KernelGame.IsZeroSum.nash_eu_sum_zero_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.nash_interchangeable
#print axioms GameTheory.KernelGame.IsZeroSum.nash_interchangeable_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.nash_p0_optimal
#print axioms GameTheory.KernelGame.IsZeroSum.nash_p0_optimal_of_bounded
#print axioms GameTheory.KernelGame.IsZeroSum.socialWelfare_eq_zero
#print axioms GameTheory.KernelGame.IsZeroSum.socialWelfare_eq_zero_of_bounded
#print axioms GameTheory.KernelGame.ParetoDominates_iff_ParetoDominatesFor_eu
#print axioms GameTheory.KernelGame.StrictlyDominates_iff_StrictlyDominatesFor_eu
#print axioms GameTheory.KernelGame.WeaklyDominates_iff_WeaklyDominatesFor_eu
#print axioms GameTheory.KernelGame.continuous_mixedExtension_eu_profileFromMixedSimplex
#print axioms GameTheory.KernelGame.continuous_mixedExtension_eu_profileFromMixedSimplex_of_bounded
#print axioms GameTheory.KernelGame.continuous_mixedExtension_eu_update_profileFromMixedSimplex
#print axioms GameTheory.KernelGame.continuous_mixedExtension_eu_update_profileFromMixedSimplex_of_bounded
#print axioms GameTheory.KernelGame.continuous_mixedGainOnMixedSimplex_of_continuous_mixedEu
#print axioms GameTheory.KernelGame.continuous_nashMapOnMixedSimplex
#print axioms GameTheory.KernelGame.continuous_nashMapOnMixedSimplex_of_bounded
#print axioms GameTheory.KernelGame.continuous_nashMapOnMixedSimplex_of_continuous_mixedEu
#print axioms GameTheory.KernelGame.continuous_nashMapOnMixedSimplex_of_continuous_mixedEu_deviation
#print axioms GameTheory.KernelGame.continuous_nashMapOnMixedSimplex_of_continuous_mixedGainOnMixedSimplex
#print axioms GameTheory.KernelGame.continuous_pospart
#print axioms GameTheory.KernelGame.correlatedOutcome_pure
#print axioms GameTheory.KernelGame.deviationDistribution_apply
#print axioms GameTheory.KernelGame.deviationDistribution_id
#print axioms GameTheory.KernelGame.dominant_is_nash
#print axioms GameTheory.KernelGame.dominant_is_nash_for
#print axioms GameTheory.KernelGame.eu_abs_le_of_bounded
#print axioms GameTheory.KernelGame.eu_ofEU
#print axioms GameTheory.KernelGame.exists_securityStrategy
#print axioms GameTheory.KernelGame.gainSumOnMixedSimplex_nonneg
#print axioms GameTheory.KernelGame.gainSum_nonneg
#print axioms GameTheory.KernelGame.guarantees_iff_worstCaseEUInf_ge
#print axioms GameTheory.KernelGame.guarantees_iff_worstCaseEU_ge
#print axioms GameTheory.KernelGame.isNash_iff_gains_nonpos
#print axioms GameTheory.KernelGame.isNash_iff_gains_nonpos_of_bounded
#print axioms GameTheory.KernelGame.isSaddlePoint_iff_isNash
#print axioms GameTheory.KernelGame.le_securityLevelSup_of_forall_eu_ge
#print axioms GameTheory.KernelGame.le_securityLevel_of_forall_eu_ge
#print axioms GameTheory.KernelGame.mixedExtension_Strategy
#print axioms GameTheory.KernelGame.mixedExtension_eu
#print axioms GameTheory.KernelGame.mixedExtension_eu_of_bounded
#print axioms GameTheory.KernelGame.mixedExtension_eu_update
#print axioms GameTheory.KernelGame.mixedExtension_eu_update_of_bounded
#print axioms GameTheory.KernelGame.mixedExtension_isZeroSum
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_bounded
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_nashMapOnMixedSimplex_approx
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_nashMapOnMixedSimplex_approxOnly
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_nashMapOnMixedSimplex_approxOnly_of_bounded
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_nashMapOnMixedSimplex_approx_of_bounded
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_nashMapOnMixedSimplex_fixed_point
#print axioms GameTheory.KernelGame.mixed_nash_exists_of_nashMapOnMixedSimplex_fixed_point_of_bounded
#print axioms GameTheory.KernelGame.nashMapOnMixedSimplex_apply
#print axioms GameTheory.KernelGame.nashMap_fp_identity
#print axioms GameTheory.KernelGame.nashMap_nonneg
#print axioms GameTheory.KernelGame.nashMap_sum_one
#print axioms GameTheory.KernelGame.nashMap_weightFixedPoint_of_mixedSimplexFixedPoint
#print axioms GameTheory.KernelGame.nashMap_weightFixedPoint_of_nashMapOnMixedSimplex_approx
#print axioms GameTheory.KernelGame.nashMap_weightFixedPoint_of_nashMapOnMixedSimplex_approxOnly
#print axioms GameTheory.KernelGame.nash_eu_ge_securityLevel
#print axioms GameTheory.KernelGame.nash_eu_ge_securityLevelSup
#print axioms GameTheory.KernelGame.nash_fp_is_nash_of_bounded
#print axioms GameTheory.KernelGame.nash_p0_cap
#print axioms GameTheory.KernelGame.ofEU_Strategy
#print axioms GameTheory.KernelGame.pospart_eq_zero_iff
#print axioms GameTheory.KernelGame.pospart_mul_self
#print axioms GameTheory.KernelGame.pospart_nonneg
#print axioms GameTheory.KernelGame.realToPmf_apply
#print axioms GameTheory.KernelGame.realToPmf_toReal
#print axioms GameTheory.KernelGame.toGameForm_Outcome
#print axioms GameTheory.KernelGame.toGameForm_Strategy
#print axioms GameTheory.KernelGame.toGameForm_outcomeKernel
#print axioms GameTheory.KernelGame.toGameForm_withUtility
#print axioms GameTheory.KernelGame.udistPlayer_eq_udist_bind
#print axioms GameTheory.KernelGame.udistPlayer_pure
#print axioms GameTheory.KernelGame.udist_pure
#print axioms GameTheory.KernelGame.von_neumann_minimax
#print axioms GameTheory.KernelGame.von_neumann_minimax_of_bounded
#print axioms GameTheory.KernelGame.weighted_gain_sum_zero
#print axioms GameTheory.KernelGame.weighted_gain_sum_zero_of_bounded
#print axioms GameTheory.KernelGame.worstCaseEUInf_guarantees
#print axioms GameTheory.KernelGame.worstCaseEUInf_le
#print axioms GameTheory.KernelGame.worstCaseEU_guarantees
#print axioms GameTheory.KernelGame.worstCaseEU_le
#print axioms GameTheory.continuous_fromMixedSet
#print axioms GameTheory.continuous_toMixedSet
#print axioms GameTheory.convex_mixedSimplexAsSet
#print axioms GameTheory.exists_fixedPoint_of_approx_on_compact
#print axioms GameTheory.exists_fixedPoint_of_approx_on_mixedSimplex
#print axioms GameTheory.fromMixedSet_toMixedSet
#print axioms GameTheory.isCompact_mixedSimplexAsSet
#print axioms GameTheory.nonempty_mixedSimplexAsSet
#print axioms GameTheory.toMixedSet_fromMixedSet
#print axioms InfoStateCore.identity_Carrier
#print axioms InfoStateCore.identity_current
#print axioms InfoStateCore.identity_push
#print axioms InfoStateCore.identity_start
#print axioms IteratedDerivPolynomial.exists_antideriv
#print axioms IteratedDerivPolynomial.iteratedDeriv_eq_zero_imp_poly
#print axioms IteratedDerivPolynomial.iteratedDeriv_eval
#print axioms IteratedDerivPolynomial.iteratedDeriv_succ_eq_zero_of_natDegree_le
#print axioms Math.Coupling.hasCoupling_proj_iff_map_eq
#print axioms Math.Optimization.LocalGlobal.all_nonpos_of_weighted_pospart_fixedPoint
#print axioms Math.Optimization.LocalGlobal.isFixedPoint_of_eq
#print axioms Math.Optimization.LocalGlobal.locallyOptimal_add
#print axioms Math.Optimization.LocalGlobal.locallyOptimal_of_global_on_set
#print axioms Math.Optimization.LocalGlobal.locallyOptimal_of_move_family
#print axioms Math.Optimization.LocalGlobal.locallyOptimal_smul_nonneg
#print axioms Math.Optimization.LocalGlobal.max_mul_self_eq_sq
#print axioms Math.Optimization.LocalGlobal.noImprovement_add
#print axioms Math.Optimization.LocalGlobal.noImprovement_at_of_fixed
#print axioms Math.Optimization.LocalGlobal.noImprovement_of_move_family
#print axioms Math.Optimization.LocalGlobal.noImprovement_smul_nonneg
#print axioms Math.PMFProduct.ENNReal_tsum_pi
#print axioms Math.PMFProduct.ENNReal_tsum_pi_fin
#print axioms Math.PMFProduct.IgnoresP_and
#print axioms Math.PMFProduct.IgnoresP_iff
#print axioms Math.PMFProduct.IgnoresP_imp
#print axioms Math.PMFProduct.IgnoresP_not
#print axioms Math.PMFProduct.IgnoresP_of_Ignores
#print axioms Math.PMFProduct.IgnoresP_or
#print axioms Math.PMFProduct.Ignores_app2
#print axioms Math.PMFProduct.Ignores_comp
#print axioms Math.PMFProduct.Ignores_const
#print axioms Math.PMFProduct.Ignores_coord_eq
#print axioms Math.PMFProduct.Ignores_coord_pred
#print axioms Math.PMFProduct.Ignores_finset_prod
#print axioms Math.PMFProduct.Ignores_fst
#print axioms Math.PMFProduct.Ignores_ite
#print axioms Math.PMFProduct.Ignores_of_IgnoresP
#print axioms Math.PMFProduct.Ignores_of_pointwise
#print axioms Math.PMFProduct.Ignores_prod_mk
#print axioms Math.PMFProduct.Ignores_snd
#print axioms Math.PMFProduct.Ignores₂_of_pointwise
#print axioms Math.PMFProduct.foldl_update_family_eq_of_nodup
#print axioms Math.PMFProduct.ignores_replaceOn_eq
#print axioms Math.PMFProduct.pmfMass_pmfPi_coord
#print axioms Math.PMFProduct.pmfMass_pmfPi_forall
#print axioms Math.PMFProduct.pmfPiMass_le_one
#print axioms Math.PMFProduct.pmfPiMass_ne_top
#print axioms Math.PMFProduct.pmfPiMass_true
#print axioms Math.PMFProduct.pmfPi_apply
#print axioms Math.PMFProduct.pmfPi_apply_update_family
#print axioms Math.PMFProduct.pmfPi_bind_comm_fresh
#print axioms Math.PMFProduct.pmfPi_bind_comm_fresh_support
#print axioms Math.PMFProduct.pmfPi_bind_eq_of_forall_ignores
#print axioms Math.PMFProduct.pmfPi_bind_eval
#print axioms Math.PMFProduct.pmfPi_bind_factor
#print axioms Math.PMFProduct.pmfPi_bind_ignores_coord
#print axioms Math.PMFProduct.pmfPi_bind_ignores_coord_finset
#print axioms Math.PMFProduct.pmfPi_bind_ignores_coord_list
#print axioms Math.PMFProduct.pmfPi_bind_indep
#print axioms Math.PMFProduct.pmfPi_bind_pmfPi_of_disjoint_coords
#print axioms Math.PMFProduct.pmfPi_bind_update_map
#print axioms Math.PMFProduct.pmfPi_bind_update_pure
#print axioms Math.PMFProduct.pmfPi_cond_coord
#print axioms Math.PMFProduct.pmfPi_cond_coord_other_marginal
#print axioms Math.PMFProduct.pmfPi_cond_coord_push_other
#print axioms Math.PMFProduct.pmfPi_cond_prob_invariant_of_ignores
#print axioms Math.PMFProduct.pmfPi_coord_mass
#print axioms Math.PMFProduct.pmfPi_coord_mass_tsum
#print axioms Math.PMFProduct.pmfPi_event_ratio_invariant_of_ignores
#print axioms Math.PMFProduct.pmfPi_expect_indep
#print axioms Math.PMFProduct.pmfPi_map_bind
#print axioms Math.PMFProduct.pmfPi_mass_invariant_of_ignores
#print axioms Math.PMFProduct.pmfPi_pure
#print axioms Math.PMFProduct.pmfPi_push_coord
#print axioms Math.PMFProduct.pmfPi_push_coordwise
#print axioms Math.PMFProduct.pmfPi_update_bind
#print axioms Math.PMFProduct.pmfPi_update_family_mul
#print axioms Math.PMFProduct.pmf_bind_disintegrate
#print axioms Math.PMFProduct.prod_erase_update_eq
#print axioms Math.PMFProduct.prod_factor_erase
#print axioms Math.PMFProduct.pushforward_support_fibre
#print axioms Math.PMFProduct.replaceOn_apply
#print axioms Math.PMFProduct.replaceOn_empty
#print axioms Math.PMFProduct.replaceOn_insert
#print axioms Math.PMFProduct.replaceOn_univ_diff
#print axioms Math.PMFProduct.replaceOn_univ_snd
#print axioms Math.PMFProduct.sum_pmfPi_factor
#print axioms Math.PMFProduct.sum_univ_eq_sum_univ_of_involutive
#print axioms Math.PMFProduct.swapJA_involutive
#print axioms Math.PMFProduct.tsum_eq_tsum_of_involutive
#print axioms Math.PMFProduct.tsum_pmfPi_factor
#print axioms Math.PMFProduct.update_family_other
#print axioms Math.PMFProduct.update_family_same
#print axioms Math.PMFProduct.update_ne
#print axioms Math.PMFProduct.update_self
#print axioms Math.PMFProduct.update_update_comm
#print axioms Math.PMFProduct.update_update_same
#print axioms Math.ParameterizedChain.append_singleton_inj
#print axioms Math.ParameterizedChain.condRun_eq_mixedRun
#print axioms Math.ParameterizedChain.condStep_step_eq
#print axioms Math.ParameterizedChain.condStep_weighted_eq
#print axioms Math.ParameterizedChain.exists_realizing_steps
#print axioms Math.ParameterizedChain.exists_realizing_steps_outcome
#print axioms Math.ParameterizedChain.pureRun_length
#print axioms Math.ParameterizedChain.pureRun_step_nonzero
#print axioms Math.ParameterizedChain.pureRun_succ_append
#print axioms Math.ParameterizedChain.pureRun_succ_nil
#print axioms Math.ParameterizedChain.pureRun_take_nonzero
#print axioms Math.ParameterizedChain.reweightPMF_apply
#print axioms Math.ParameterizedChain.reweightPMF_degenerate
#print axioms Math.ParameterizedChain.reweightPMF_eq_of_cross_mul
#print axioms Math.ParameterizedChain.reweightPMF_fallback
#print axioms Math.ParameterizedChain.reweightPMF_pmfPi
#print axioms Math.ParameterizedChain.reweightPMF_pmfPi_push_coord_of_ignores
#print axioms Math.ParameterizedChain.reweightPMF_pmfPi_push_coord_of_ignores'
#print axioms Math.ParameterizedChain.reweightPMF_scale
#print axioms Math.ParameterizedChain.reweightPMF_support_subset
#print axioms Math.Probability.Kernel.comp_apply
#print axioms Math.Probability.Kernel.comp_assoc
#print axioms Math.Probability.Kernel.comp_id_left
#print axioms Math.Probability.Kernel.comp_id_right
#print axioms Math.Probability.Kernel.pushforward_apply
#print axioms Math.Probability.Kernel.pushforward_comp
#print axioms Math.Probability.Kernel.pushforward_ofFun
#print axioms Math.Probability.exists_abs_bound_of_finite
#print axioms Math.Probability.expect_bind
#print axioms Math.Probability.expect_bind_of_bounded
#print axioms Math.Probability.expect_bind_summable_of_bounded
#print axioms Math.Probability.expect_const
#print axioms Math.Probability.expect_eq_sum
#print axioms Math.Probability.expect_map_fintype_source
#print axioms Math.Probability.expect_map_fintype_target
#print axioms Math.Probability.expect_pure
#print axioms Math.Probability.expect_summable_of_bounded
#print axioms Math.Probability.pmf_toReal_sum_one
#print axioms Math.Probability.pmf_toReal_summable
#print axioms Math.Probability.pmf_toReal_tsum_one
#print axioms Math.ProbabilityMassFunction.allEvents_append_singleton
#print axioms Math.ProbabilityMassFunction.allEvents_cons
#print axioms Math.ProbabilityMassFunction.allEvents_nil
#print axioms Math.ProbabilityMassFunction.bind_apply_eq_sum_sum_fiber
#print axioms Math.ProbabilityMassFunction.bind_assoc
#print axioms Math.ProbabilityMassFunction.bind_congr_of_ne_zero
#print axioms Math.ProbabilityMassFunction.bind_congr_on_support
#print axioms Math.ProbabilityMassFunction.bind_heq
#print axioms Math.ProbabilityMassFunction.bind_pure_eq_pushforward
#print axioms Math.ProbabilityMassFunction.bind_pushforward_condOn
#print axioms Math.ProbabilityMassFunction.condOn_apply
#print axioms Math.ProbabilityMassFunction.eq_zero_of_expect_eq_zero_of_nonpos_of_pos
#print axioms Math.ProbabilityMassFunction.eq_zero_of_pushforward_eq_zero
#print axioms Math.ProbabilityMassFunction.expect_bind_congr_on_support
#print axioms Math.ProbabilityMassFunction.expect_congr_of_ne_zero
#print axioms Math.ProbabilityMassFunction.expect_congr_on_support
#print axioms Math.ProbabilityMassFunction.expect_mono_of_pointwise
#print axioms Math.ProbabilityMassFunction.expect_mono_of_pointwise_bounded
#print axioms Math.ProbabilityMassFunction.expect_mono_of_pointwise_summable
#print axioms Math.ProbabilityMassFunction.expect_pushforward
#print axioms Math.ProbabilityMassFunction.expect_pushforward_of_bounded
#print axioms Math.ProbabilityMassFunction.expect_pushforward_of_bounded_on_source
#print axioms Math.ProbabilityMassFunction.foldl_bind_append
#print axioms Math.ProbabilityMassFunction.foldl_bind_congr
#print axioms Math.ProbabilityMassFunction.foldl_bind_eq_bind_foldl_pure
#print axioms Math.ProbabilityMassFunction.le_pushforward_apply
#print axioms Math.ProbabilityMassFunction.pmfCond_apply
#print axioms Math.ProbabilityMassFunction.pmfCond_ne_zero_implies
#print axioms Math.ProbabilityMassFunction.pmfMass_and_eq_mul_cond
#print axioms Math.ProbabilityMassFunction.pmfMass_and_eq_zero_of_left_zero
#print axioms Math.ProbabilityMassFunction.pmfMass_eq_toOuterMeasure
#print axioms Math.ProbabilityMassFunction.pmfMass_event_chain
#print axioms Math.ProbabilityMassFunction.pmfMass_event_chain_aux
#print axioms Math.ProbabilityMassFunction.pmfMass_mono
#print axioms Math.ProbabilityMassFunction.pmfMass_ne_top
#print axioms Math.ProbabilityMassFunction.pmfMass_pushforward
#print axioms Math.ProbabilityMassFunction.pmfMass_true
#print axioms Math.ProbabilityMassFunction.pure_heq
#print axioms Math.ProbabilityMassFunction.pushforward_apply_eq_pmfMass
#print axioms Math.ProbabilityMassFunction.pushforward_bind
#print axioms Math.ProbabilityMassFunction.pushforward_comp
#print axioms Math.ProbabilityMassFunction.pushforward_id
#print axioms Math.ProbabilityMassFunction.pushforward_pure
#print axioms Math.ProbabilityMassFunction.pushforward_pushforward
#print axioms Math.ProbabilityMassFunction.pushforward_support_fibre
#print axioms Math.TraceRun.append_singleton_inj
#print axioms Math.TraceRun.traceRun_length
#print axioms Math.TraceRun.traceRun_map_of_hom
#print axioms Math.TraceRun.traceRun_step_nonzero
#print axioms Math.TraceRun.traceRun_succ
#print axioms Math.TraceRun.traceRun_succ_append
#print axioms Math.TraceRun.traceRun_succ_nil
#print axioms Math.TraceRun.traceRun_zero
#print axioms ObsModel.PerStepActionRecall.toStepActionDeterminism
#print axioms ObsModel.PerStepPlayerRecall.action_eq
#print axioms ObsModel.PerStepPlayerRecall.toAction
#print axioms ObsModel.PlayerStepRecall.action_eq
#print axioms ObsModel.PlayerStepRecall.toReachable
#print axioms ObsModel.PlayerStepRecall.toTrace
#print axioms ObsModel.ReachablePlayerStepRecall.action_eq
#print axioms ObsModel.TracePlayerStepRecall.action_eq
#print axioms ObsModel.actionPosteriorLocal_toCore
#print axioms ObsModel.action_component_unique_of_pspr
#print axioms ObsModel.action_unique_of_psar
#print axioms ObsModel.cast_eq_of_subsingleton
#print axioms ObsModel.conditioning_preserves_product
#print axioms ObsModel.correlated_realization
#print axioms ObsModel.currentObs_projectStates
#print axioms ObsModel.currentObs_projectStatesFrom
#print axioms ObsModel.horizonSeparation_toCore
#print axioms ObsModel.jointActionDist_obs_heq
#print axioms ObsModel.kuhn_behavioral_to_mixed
#print axioms ObsModel.kuhn_mixed_to_behavioral_decomposed
#print axioms ObsModel.kuhn_mixed_to_behavioral_pspr
#print axioms ObsModel.kuhn_mixed_to_behavioral_semantic
#print axioms ObsModel.kuhn_mixed_to_behavioral_trace
#print axioms ObsModel.mediator_product_of_product
#print axioms ObsModel.mediator_step_eq_condStep
#print axioms ObsModel.mixedToMediator_obs_heq
#print axioms ObsModel.noNontrivialInfoStateRepeat_toCore
#print axioms ObsModel.obsEq_of_projectStates_append
#print axioms ObsModel.obsEq_of_projectStates_getLast
#print axioms ObsModel.obsLocalFeasibilityFull_of_tracePlayerStepRecall
#print axioms ObsModel.obsLocalFeasibilityFull_toCore
#print axioms ObsModel.obsLocalFeasibility_of_playerStepRecall
#print axioms ObsModel.obsLocalFeasibility_of_pspr
#print axioms ObsModel.obsLocalFeasibility_of_reachablePlayerStepRecall
#print axioms ObsModel.obsLocalFeasibility_of_tracePlayerStepRecall
#print axioms ObsModel.obsLocalFeasibility_toCore
#print axioms ObsModel.obs_correlated_realization
#print axioms ObsModel.perStepPlayerRecall_iff_forall
#print axioms ObsModel.projectStates_eq_length
#print axioms ObsModel.projectStates_prefix_of_append
#print axioms ObsModel.pureRun_const_of_psar
#print axioms ObsModel.pureRun_cross_mul_product
#print axioms ObsModel.pureRun_eq_const_mul_indicator
#print axioms ObsModel.pureRun_nonzero_iff_action_eq
#print axioms ObsModel.pureRun_nonzero_iff_update
#print axioms ObsModel.pureRun_nonzero_last_stepReachable
#print axioms ObsModel.pureRun_nonzero_to_reachActionTrace
#print axioms ObsModel.pureRun_pairwise_cross_of_psar
#print axioms ObsModel.pureRun_succ_nonzero_iff
#print axioms ObsModel.pureRun_update_obs_local
#print axioms ObsModel.pureRun_update_obs_local_of
#print axioms ObsModel.pureRun_update_obs_local_player
#print axioms ObsModel.pureRun_update_obs_local_pspr
#print axioms ObsModel.pureRun_update_obs_local_trace
#print axioms ObsModel.pureStep_action_eq_of_psar
#print axioms ObsModel.pureStep_component_eq_of_playerRecall
#print axioms ObsModel.pureStep_component_eq_of_pspr
#print axioms ObsModel.pureStep_component_eq_of_reachablePlayerRecall
#print axioms ObsModel.pureStep_component_eq_of_tracePlayerRecall
#print axioms ObsModel.pureStep_cross_ratio
#print axioms ObsModel.pureStep_eq
#print axioms ObsModel.pureStep_eq_of_action_eq
#print axioms ObsModel.pureStep_eq_of_nonzero_same
#print axioms ObsModel.pureStep_nonzero_iff_action_eq
#print axioms ObsModel.pureStep_nonzero_iff_forall_player
#print axioms ObsModel.reweightPMF_pureRun_obs_invariant
#print axioms ObsModel.reweightPMF_update_obs_local
#print axioms ObsModel.reweightPMF_update_obs_local_of
#print axioms ObsModel.reweightPMF_update_obs_local_player
#print axioms ObsModel.reweightPMF_update_obs_local_pspr
#print axioms ObsModel.reweightPMF_update_obs_local_trace
#print axioms ObsModel.runDistPure_eq_pureRun
#print axioms ObsModel.runDist_eq_of_corrProduct
#print axioms ObsModel.runDist_eq_of_stepIndependence
#print axioms ObsModel.stateDepth_projectStates
#print axioms ObsModel.stateSnapshot_projectStates
#print axioms ObsModel.stateSnapshot_projectStatesFrom
#print axioms ObsModel.stepDistCorr_eq_stepDist_of_product
#print axioms ObsModel.stepReachable_init
#print axioms ObsModel.stepReachable_step
#print axioms ObsModel.sum_mul_pmf_ne_top
#print axioms ObsModelCore.PerStepActionRecall.toStepActionDeterminism
#print axioms ObsModelCore.StepActionDeterminism.toMassInvariant
#print axioms ObsModelCore.StepActionDeterminism.toSupportFactorization
#print axioms ObsModelCore.StepSupportFactorization.toRunSupportFactorization
#print axioms ObsModelCore.actionPosteriorLocal_of_obsLocalFeasibility
#print axioms ObsModelCore.correlated_realization
#print axioms ObsModelCore.currentInfoState_subsingleton_of_repeated_on_reachable_trace
#print axioms ObsModelCore.currentObs_projectStates
#print axioms ObsModelCore.currentObs_projectStatesFrom
#print axioms ObsModelCore.jointActionDist_pureToBehavioral
#print axioms ObsModelCore.jointActionDist_pureToBehavioral_m2b
#print axioms ObsModelCore.kuhn_behavioral_to_mixed
#print axioms ObsModelCore.kuhn_mixed_to_behavioral_of_obsLocal
#print axioms ObsModelCore.kuhn_mixed_to_behavioral_of_runSupport
#print axioms ObsModelCore.kuhn_mixed_to_behavioral_semantic
#print axioms ObsModelCore.lastState_append_singleton
#print axioms ObsModelCore.marginal_stepDist
#print axioms ObsModelCore.mediator_step_eq_condStep
#print axioms ObsModelCore.mixedToBehavioralProfileWithFallback_eq_factorAt
#print axioms ObsModelCore.mixedToBehavioralProfileWithFallback_runDist
#print axioms ObsModelCore.mixedToMediator_eq_pmfPi_factor
#print axioms ObsModelCore.mixedToMediator_eq_pmfPi_factor_of_run
#print axioms ObsModelCore.obsLocalFeasibilityFull_of_localSupportSignatureFull
#print axioms ObsModelCore.obsLocalFeasibilityFull_toRunSupportFactorization
#print axioms ObsModelCore.obsLocalFeasibility_of_localSupportSignature
#print axioms ObsModelCore.pureRun_const_of_support
#print axioms ObsModelCore.pureRun_cross_mul_product
#print axioms ObsModelCore.pureRun_cross_mul_product_of_run
#print axioms ObsModelCore.pureRun_nonzero_iff_update
#print axioms ObsModelCore.pureRun_succ_nonzero_iff
#print axioms ObsModelCore.pureStep_eq
#print axioms ObsModelCore.pureStep_eq_of_nonzero_same
#print axioms ObsModelCore.pureStep_nonzero_iff_action_eq
#print axioms ObsModelCore.pureStep_nonzero_iff_forall_player
#print axioms ObsModelCore.reachableInfoStateWithin_mono
#print axioms ObsModelCore.reachableInfoStateWithin_projectStates
#print axioms ObsModelCore.reweightPMF_update_obs_local_of
#print axioms ObsModelCore.runDistPure_congr_of_agree_within
#print axioms ObsModelCore.runDistPure_congr_on_trace
#print axioms ObsModelCore.runDistPure_eq_pureRun
#print axioms ObsModelCore.runDistPure_support_length
#print axioms ObsModelCore.runDist_bind_interp
#print axioms ObsModelCore.runDist_congr
#print axioms ObsModelCore.runDist_eq_of_correlatedStepIndependence
#print axioms ObsModelCore.runDist_eq_of_stepIndependence
#print axioms ObsModelCore.scalar_indep
#print axioms ObsModelCore.stepDistCorr_eq_stepDist_of_product
#print axioms ObsModelCore.stepDist_pureToBehavioral
#print axioms ObsModelCore.stepDist_pureToBehavioral_congr
#print axioms ObsModelCore.stepDist_pureToBehavioral_m2b
#print axioms ObsModelCore.stepIndependence_bridge
#print axioms ObsModelCore.sum_mul_pmf_ne_top
#print axioms ObsModelCore.swapBy_weight_eq
#print axioms ObsModelCore.swapProfileBy_involutive
#print axioms PolynomialDistribution.aePolynomial_of_annihilates_moment_vanishing
#print axioms RidgePowersSpan.ridgePow_span
#print axioms Semantics.Transition.exists_reachBy_iff_reaches
#print axioms Semantics.Transition.exists_reachBy_of_reaches
#print axioms Semantics.Transition.obs_eq_of_reachBy
#print axioms Semantics.Transition.obs_eq_of_reaches
#print axioms Semantics.Transition.reachBy_append
#print axioms Semantics.Transition.reachBy_append_singleton
#print axioms Semantics.Transition.reachBy_map_labels
#print axioms Semantics.Transition.reachBy_map_states
#print axioms Semantics.Transition.reachBy_nil
#print axioms Semantics.Transition.reachBy_singleton
#print axioms Semantics.Transition.reachBy_split
#print axioms Semantics.Transition.reaches_map_states
#print axioms Semantics.Transition.reaches_of_reachBy
#print axioms SmoothCompactAntideriv.exists_iteratedDeriv_eq_of_moments_zero
#print axioms UniformRiemannConvolution.tendstoUniformly_riemannSum_aeContinuous
#print axioms UniformRiemannConvolution.tendstoUniformly_riemannSum_continuous
#print axioms UniversalApproximation.Leshno.AEPolyOn.add
#print axioms UniversalApproximation.Leshno.AEPolyOn.smul
#print axioms UniversalApproximation.Leshno.ApproxByGen.add
#print axioms UniversalApproximation.Leshno.ApproxByGen.smul
#print axioms UniversalApproximation.Leshno.ClassM.aestronglyMeasurable
#print axioms UniversalApproximation.Leshno.ClassM.locallyIntegrable
#print axioms UniversalApproximation.Leshno.ClassM.of_continuous
#print axioms UniversalApproximation.Leshno.Pd_isClosed
#print axioms UniversalApproximation.Leshno.T_isClosed
#print axioms UniversalApproximation.Leshno.aeEq_poly_of_affine
#print axioms UniversalApproximation.Leshno.aePolyOn_genFun
#print axioms UniversalApproximation.Leshno.aePolyOn_of_mem_genSpan
#print axioms UniversalApproximation.Leshno.aePolyOn_zero
#print axioms UniversalApproximation.Leshno.aePolynomial_not_dense
#print axioms UniversalApproximation.Leshno.approxByGen_ridge_of_compact_image
#print axioms UniversalApproximation.Leshno.approxByGen_zero
#print axioms UniversalApproximation.Leshno.contDiff_mollify
#print axioms UniversalApproximation.Leshno.continuous_cvec
#print axioms UniversalApproximation.Leshno.cvec_apply
#print axioms UniversalApproximation.Leshno.cvec_mem_Kset
#print axioms UniversalApproximation.Leshno.denselyApproximates_of_forall_T_eq_top
#print axioms UniversalApproximation.Leshno.deriv_pow_mem
#print axioms UniversalApproximation.Leshno.exists_deriv_ne
#print axioms UniversalApproximation.Leshno.exists_nonpoly_mollify
#print axioms UniversalApproximation.Leshno.genFun_reparam_mem
#print axioms UniversalApproximation.Leshno.isCompact_Kset
#print axioms UniversalApproximation.Leshno.isPolynomialFun_of_continuous_of_aePolynomial
#print axioms UniversalApproximation.Leshno.leshno_dense
#print axioms UniversalApproximation.Leshno.leshno_dense_iff
#print axioms UniversalApproximation.Leshno.mem_T_iff_mem_Tplain
#print axioms UniversalApproximation.Leshno.mollify_eq_convolution
#print axioms UniversalApproximation.Leshno.mollify_ridge_mem_T
#print axioms UniversalApproximation.Leshno.monomial_notMem_Pd
#print axioms UniversalApproximation.Leshno.quasiMeasurePreserving_affine
#print axioms UniversalApproximation.Leshno.restrictLM_apply
#print axioms UniversalApproximation.Leshno.restrictLM_mem_Pd
#print axioms UniversalApproximation.Leshno.ridge_density
#print axioms UniversalApproximation.Leshno.ridge_mem_T
#print axioms UniversalApproximation.Leshno.smooth_engine
#print axioms UniversalApproximation.Leshno.subset_of_ae_restrict_mem
#print axioms UniversalApproximation.Leshno.univariate_density
#print axioms almost_surjective_of_insert_index
#print axioms boundary_is_A_or_B
#print axioms brouwer_fixedPoints_nonempty
#print axioms brouwer_fixed_point
#print axioms brouwer_fixed_point_isFixedPt
#print axioms caratheodory_1
#print axioms case_ABC_count_disj
#print axioms case_AC_ex_unique
#print axioms case_A_not_zero
#print axioms case_A_parent_count
#print axioms case_BC_ex_unique
#print axioms case_B_boundary
#print axioms case_B_not_last
#print axioms case_B_parent_count
#print axioms case_C_parent_count
#print axioms case_D_iff_not_end_1
#print axioms case_D_iff_not_end_2
#print axioms case_D_parent_count
#print axioms ccc_add
#print axioms ccc_fun_case_D_iff
#print axioms ccc_fun_is_insert_index
#print axioms ccc_fun_strict_mono
#print axioms ccc_pos
#print axioms char_complete_face
#print axioms child_map_applied
#print axioms child_map_inj
#print axioms child_map_last
#print axioms child_map_surj_on
#print axioms child_simplex_char
#print axioms complete_boundary_face_last
#print axioms complete_child_uniq
#print axioms complete_simplex_iff
#print axioms delete_vertex_ccc_fun_match
#print axioms delete_vertex_inj
#print axioms delete_vertex_is_face
#print axioms delete_vertex_simplex
#print axioms dist_discrete_map
#print axioms fixed_point_unit_cube
#print axioms fixed_point_unit_cube_isFixedPt
#print axioms handshake_1
#print axioms handshake_2
#print axioms handshake_3
#print axioms homeo_of_finrank_eq
#print axioms homeo_unit_ball
#print axioms homeo_unit_cube_of_convex_compact
#print axioms incomplete_childs
#print axioms induction_start
#print axioms insert_index_inj
#print axioms insert_index_ne
#print axioms insert_index_strict_mono
#print axioms insert_vertex
#print axioms is_id_of_strict_mono
#print axioms is_insert_index_of_strict_mono
#print axioms kakutani_fixed_point
#print axioms last_eq_first_add_one
#print axioms last_of_simplex
#print axioms le_add_one_of_simplex
#print axioms mem_of_convex_comb
#print axioms monotone_1_of_simplex
#print axioms monotone_2_of_simplex
#print axioms nearby_points
#print axioms odd_of_boundary_faces
#print axioms one_of_ABCD
#print axioms p_ne_zero_of_cube
#print axioms parent_count
#print axioms parent_injective
#print axioms parent_simplex_case_AC
#print axioms parent_simplex_case_BC
#print axioms parent_simplex_case_D
#print axioms reduced_label_props_1
#print axioms reduced_label_props_2
#print axioms reduced_label_props_3
#print axioms rl_inj_of_complete
#print axioms same_delete_index_eq_iff
#print axioms set_valued_map_approx_fixed_point
#print axioms strong_cubical_sperner
#print axioms sub_ICC_of_convex_comb
#print axioms surround_index
#print axioms unique_const_ABC
#print axioms unit_cube_homeo_unit_ball
#print axioms weaker_cubical_sperner
#print axioms zero_ne_last

/-! Generated unified-ontology-2026 audit surface. Regenerate with
      scripts/ci/generate_probability_audit_surface.py --write
    These declarations are elaborated by the all-module CI plan but were
    absent from the release audit surface; the block is generated from the
    declaration sites, so it cannot name a theorem that does not exist. -/
#print axioms JurisLean.UnifiedOntology2026.A1_independent
#print axioms JurisLean.UnifiedOntology2026.A2_independent
#print axioms JurisLean.UnifiedOntology2026.A3_independent
#print axioms JurisLean.UnifiedOntology2026.A4_independent
#print axioms JurisLean.UnifiedOntology2026.A5_independent
#print axioms JurisLean.UnifiedOntology2026.A6_independent
#print axioms JurisLean.UnifiedOntology2026.A7_independent
#print axioms JurisLean.UnifiedOntology2026.A8_independent
#print axioms JurisLean.UnifiedOntology2026.M0_nonempty_witnesses
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A1
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A2
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A3
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A4
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A5
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A6
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A7
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_A8
#print axioms JurisLean.UnifiedOntology2026.M0_satisfies_all
#print axioms JurisLean.UnifiedOntology2026.activeDocs_no_retroactive_leakage
#print axioms JurisLean.UnifiedOntology2026.admin_art74_separates_preserved_from_not_applicable
#print axioms JurisLean.UnifiedOntology2026.admin_filing_clock_void_misinformed_deducted_reopened
#print axioms JurisLean.UnifiedOntology2026.admin_illegal_not_revoked_orthogonal
#print axioms JurisLean.UnifiedOntology2026.all_lawful_policy_joint_reachable_iff
#print axioms JurisLean.UnifiedOntology2026.allocStructuredPools_conservation
#print axioms JurisLean.UnifiedOntology2026.allocStructuredPools_scarcity_and_subordination_guards
#print axioms JurisLean.UnifiedOntology2026.allocStructuredPools_scarcity_blocks_subrogation_and_equity
#print axioms JurisLean.UnifiedOntology2026.allocWaterfall_zero_pay
#print axioms JurisLean.UnifiedOntology2026.art31_unread_does_not_rebut_and_trival_cases
#print axioms JurisLean.UnifiedOntology2026.axes7_to_9_require_official_decision
#print axioms JurisLean.UnifiedOntology2026.axioms_A1_A8_consistent_and_independent
#print axioms JurisLean.UnifiedOntology2026.axis10_requires_performance_event
#print axioms JurisLean.UnifiedOntology2026.backwardLeg_iff_exists_policy
#print axioms JurisLean.UnifiedOntology2026.backwardRes_iff_exists_policy
#print axioms JurisLean.UnifiedOntology2026.bankruptcy_art93_sequential_additivity
#print axioms JurisLean.UnifiedOntology2026.bisim_antitone_refinement
#print axioms JurisLean.UnifiedOntology2026.bisim_non_recovery
#print axioms JurisLean.UnifiedOntology2026.causal_conditioning_and_jepa_noninterference
#print axioms JurisLean.UnifiedOntology2026.cert_three_state_disjoint_exhaustive
#print axioms JurisLean.UnifiedOntology2026.closed_total_5_55_vs_5_55_1
#print axioms JurisLean.UnifiedOntology2026.closed_total_iff_complement_zero
#print axioms JurisLean.UnifiedOntology2026.common_witness_64_combos_12_indep_false_positives
#print axioms JurisLean.UnifiedOntology2026.common_witness_implies_indep_agg
#print axioms JurisLean.UnifiedOntology2026.conservative_abstraction_sound
#print axioms JurisLean.UnifiedOntology2026.constructInput_rejects_extra_field
#print axioms JurisLean.UnifiedOntology2026.constructInput_rejects_forbidden_payload_key
#print axioms JurisLean.UnifiedOntology2026.constructInput_rejects_nested_enforceable
#print axioms JurisLean.UnifiedOntology2026.constructInput_rejects_targetFact_prefill
#print axioms JurisLean.UnifiedOntology2026.criminal_acquit_independent_of_civil_and_discipline
#print axioms JurisLean.UnifiedOntology2026.crossTrack_deduction_no_double_recovery
#print axioms JurisLean.UnifiedOntology2026.cross_track_offset_rejected
#print axioms JurisLean.UnifiedOntology2026.definiteConclusion_unique
#print axioms JurisLean.UnifiedOntology2026.derivTree_allLeaves_of_exogenous
#print axioms JurisLean.UnifiedOntology2026.derivTree_height_le_rank
#print axioms JurisLean.UnifiedOntology2026.deriv_rank_acyclic
#print axioms JurisLean.UnifiedOntology2026.diachronic_day3_vs_day6_no_conflict
#print axioms JurisLean.UnifiedOntology2026.directedOffset_preserves_direction
#print axioms JurisLean.UnifiedOntology2026.dual_cap_auditQ13_bound
#print axioms JurisLean.UnifiedOntology2026.eco_code_transition_penetration_and_dead_never_revives
#print axioms JurisLean.UnifiedOntology2026.effectiveAdminLimitDays_ge_statutory
#print axioms JurisLean.UnifiedOntology2026.effectiveExcl_triple_guard_sound
#print axioms JurisLean.UnifiedOntology2026.empty_backward_vacuous_but_assures_false
#print axioms JurisLean.UnifiedOntology2026.empty_cost_not_vacuous_in_leg
#print axioms JurisLean.UnifiedOntology2026.epistemic_r_noninterference
#print axioms JurisLean.UnifiedOntology2026.equiJoin_preserves_fibers
#print axioms JurisLean.UnifiedOntology2026.escalation_only_has_no_stable_selection
#print axioms JurisLean.UnifiedOntology2026.evalAuthorityAttribution_malicious_collusion_ratifiable
#print axioms JurisLean.UnifiedOntology2026.evalAuthorityAttribution_seal_and_messenger_guards
#print axioms JurisLean.UnifiedOntology2026.exception_defeats_general_trival
#print axioms JurisLean.UnifiedOntology2026.exclusion_yields_blank_not_negOnly
#print axioms JurisLean.UnifiedOntology2026.feas1_strong_implies_feas1_weak
#print axioms JurisLean.UnifiedOntology2026.feas1_strong_not_implies_feas2_two_account
#print axioms JurisLean.UnifiedOntology2026.feas2_implies_feas1_strong
#print axioms JurisLean.UnifiedOntology2026.feas2_not_implies_feas3_liquidity_shortfall
#print axioms JurisLean.UnifiedOntology2026.feas3_implies_feas2
#print axioms JurisLean.UnifiedOntology2026.feas3_implies_feas2_under_H4_lift
#print axioms JurisLean.UnifiedOntology2026.feas3_implies_feas2_under_H4_weak
#print axioms JurisLean.UnifiedOntology2026.feas3_not_implies_feas2_without_H4_cost_leak
#print axioms JurisLean.UnifiedOntology2026.feeUnit_exempt_and_reduction_balance
#print axioms JurisLean.UnifiedOntology2026.finMax_le_of_forall
#print axioms JurisLean.UnifiedOntology2026.finalizeIssue_impeachment_only_never_pos
#print axioms JurisLean.UnifiedOntology2026.finalizeIssue_positive_fiction_civil_vs_criminal_guard
#print axioms JurisLean.UnifiedOntology2026.fixed_policy_reachable_kernel_iff
#print axioms JurisLean.UnifiedOntology2026.grantValidDualTimeBool_eq_true_iff
#print axioms JurisLean.UnifiedOntology2026.guarantee_period_separated_from_preclusive
#print axioms JurisLean.UnifiedOntology2026.hearing1_common_result_divergent_basis
#print axioms JurisLean.UnifiedOntology2026.hyperedge_irreducible_n_ge_3
#print axioms JurisLean.UnifiedOntology2026.incomplete_world_blocks_definite
#print axioms JurisLean.UnifiedOntology2026.info4Join_assoc
#print axioms JurisLean.UnifiedOntology2026.info4Join_blank_left
#print axioms JurisLean.UnifiedOntology2026.info4Join_comm
#print axioms JurisLean.UnifiedOntology2026.info4Join_idem
#print axioms JurisLean.UnifiedOntology2026.info4Join_pos_neg_contested
#print axioms JurisLean.UnifiedOntology2026.isolated_in_every_stable_selection
#print axioms JurisLean.UnifiedOntology2026.kleeneIter_le_any_prefixed
#print axioms JurisLean.UnifiedOntology2026.kleeneIter_step_le
#print axioms JurisLean.UnifiedOntology2026.kleene_finite_lfp_exists
#print axioms JurisLean.UnifiedOntology2026.localPost_eq_fullPost_of_frame_preserved
#print axioms JurisLean.UnifiedOntology2026.lossless_quotient_iff_unique_factor
#print axioms JurisLean.UnifiedOntology2026.measure_zero_not_erased_from_law_domain
#print axioms JurisLean.UnifiedOntology2026.merged_union_masks_empty_outcome
#print axioms JurisLean.UnifiedOntology2026.mortgage_coupled_to_principal_limitation_plea
#print axioms JurisLean.UnifiedOntology2026.new_merits_separated_from_existing_final_merits
#print axioms JurisLean.UnifiedOntology2026.noSplicing_strict_separation
#print axioms JurisLean.UnifiedOntology2026.no_dead_end_not_implies_reachable
#print axioms JurisLean.UnifiedOntology2026.nonempty_finite_wit_iff_exists_minimal_wit
#print axioms JurisLean.UnifiedOntology2026.o05_duplicate_signature_rejected
#print axioms JurisLean.UnifiedOntology2026.o05_explicit_alternative_agreement_allows_solo
#print axioms JurisLean.UnifiedOntology2026.o05_extra_participant_requires_audit
#print axioms JurisLean.UnifiedOntology2026.o05_receipt_acknowledgement_not_consent
#print axioms JurisLean.UnifiedOntology2026.o05_unclear_clause_stays_pending
#print axioms JurisLean.UnifiedOntology2026.operative_deadline_guards_auto_withdraw
#print axioms JurisLean.UnifiedOntology2026.pairwise_compat_not_global_compat_pool100
#print axioms JurisLean.UnifiedOntology2026.partialEquiv_optionEquiv_roundtrip
#print axioms JurisLean.UnifiedOntology2026.per_policy_ae_kernel_iff
#print axioms JurisLean.UnifiedOntology2026.period_kind_separates_limitation_from_preclusive
#print axioms JurisLean.UnifiedOntology2026.pluginMerge_assoc
#print axioms JurisLean.UnifiedOntology2026.pluginMerge_comm
#print axioms JurisLean.UnifiedOntology2026.pluginMerge_idem
#print axioms JurisLean.UnifiedOntology2026.prefixLiquidity_implies_terminal_nonneg
#print axioms JurisLean.UnifiedOntology2026.prefixLiquidity_strictly_stronger_than_terminal
#print axioms JurisLean.UnifiedOntology2026.private_weak_allowed_requires_complete
#print axioms JurisLean.UnifiedOntology2026.procedural_admission_preserves_reality
#print axioms JurisLean.UnifiedOntology2026.protectedBisim_refl
#print axioms JurisLean.UnifiedOntology2026.protectedBisim_symm
#print axioms JurisLean.UnifiedOntology2026.protectedBisim_trans
#print axioms JurisLean.UnifiedOntology2026.public_licensed_requires_explicit_grant
#print axioms JurisLean.UnifiedOntology2026.public_no_ban_not_licensed
#print axioms JurisLean.UnifiedOntology2026.robustFunded_iff_sumMax_le
#print axioms JurisLean.UnifiedOntology2026.runsRes_implies_runsLeg_H4_lift
#print axioms JurisLean.UnifiedOntology2026.seizure_not_lifted_separated_from_still_effective
#print axioms JurisLean.UnifiedOntology2026.serialApply_eq_combined_of_noCollision
#print axioms JurisLean.UnifiedOntology2026.singleRef_quotient_bijection
#print axioms JurisLean.UnifiedOntology2026.single_basis_removal_preserves_disjunctive_validity
#print axioms JurisLean.UnifiedOntology2026.slice_juris_mat_comm
#print axioms JurisLean.UnifiedOntology2026.smallestObstruction
#print axioms JurisLean.UnifiedOntology2026.stale_redelivery_separated_from_late_learned
#print axioms JurisLean.UnifiedOntology2026.static_lossless_not_dynamic_lossless_stay_set
#print axioms JurisLean.UnifiedOntology2026.sumFinInt_add
#print axioms JurisLean.UnifiedOntology2026.sumFinInt_zero
#print axioms JurisLean.UnifiedOntology2026.terminalBudget_10_fails_12_succeeds
#print axioms JurisLean.UnifiedOntology2026.terminalLoan_balance50_not_executable
#print axioms JurisLean.UnifiedOntology2026.terminalLoan_cannot_recover_from_day8_balance
#print axioms JurisLean.UnifiedOntology2026.terminalLoan_day8_same_balance_50
#print axioms JurisLean.UnifiedOntology2026.terminalLoan_day9_retro_diverges
#print axioms JurisLean.UnifiedOntology2026.terminalLoan_exclusion_not_negates_repayment
#print axioms JurisLean.UnifiedOntology2026.terminalLoan_no_leakage_to_day8
#print axioms JurisLean.UnifiedOntology2026.three_cycle_no_stable_selection_without_escalation
#print axioms JurisLean.UnifiedOntology2026.triLe_refl
#print axioms JurisLean.UnifiedOntology2026.triLe_trans
#print axioms JurisLean.UnifiedOntology2026.two_account_known_code01_feas2_true
#print axioms JurisLean.UnifiedOntology2026.two_account_unknown_code_feas2_false
#print axioms JurisLean.UnifiedOntology2026.uniformOK_implies_stepwiseOK
#print axioms JurisLean.UnifiedOntology2026.updateSpec_iff_noCollision_and_combined
#print axioms JurisLean.UnifiedOntology2026.validAuthChainBool_eq_true_iff
#print axioms JurisLean.UnifiedOntology2026.vecParity_flipAt
#print axioms JurisLean.UnifiedOntology2026.viewAudit_extended_recovery
#print axioms JurisLean.UnifiedOntology2026.viewAudit_noRecovery
#print axioms JurisLean.UnifiedOntology2026.viewAudit_same32
#print axioms JurisLean.UnifiedOntology2026.waterfall_conservation
#print axioms JurisLean.UnifiedOntology2026.waterfall_prefix_full_head
#print axioms JurisLean.UnifiedOntology2026.whole_relation_necessary_not_sufficient
#print axioms JurisLean.UnifiedOntology2026.witnessedTrace_preserves_prefix
