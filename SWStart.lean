import SWStart.MvNRight
import SWStart.Results

/-! Check the statements and the axioms used in the proofs of the results in Teng Zhang, On the Stone–Weierstrass problem (https://hexagonmath.org/2611.01252v1). -/
#print PureSW.states
#print PureSW.pureStates
#print PureSW.SeparatesOn
#print PureSW.rightOrbit
#print PureSW.LocalStatement
#check PureSW.stable_abelian
#check PureSW.no_trace_step
#check PureSW.proposition_4_2
#check PureSW.theorem_1_2
#check PureSW.corollary_1_3
#print axioms PureSW.stable_abelian
#print axioms PureSW.no_trace_step
#print axioms PureSW.proposition_4_2
#print axioms PureSW.theorem_1_2
#print axioms PureSW.corollary_1_3

section
universe u
open PureSW
example : NoTraceStep.{u} := no_trace_step
example : SeparableCase.{u} := proposition_4_2
example : MainStatement.{u} := theorem_1_2
example : LocalStatement.{u} := corollary_1_3
end

section
open PureSW TopologicalSpace
universe u

example (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (hB : IsClosed (B : Set A)) (hA : SeparableSpace A)
    (hsep : SeparatesOn (B : Set A) (pureStates A)) : B = ⊤ :=
  proposition_4_2 A B hB hA hsep

example (A : Type u) [NonUnitalCStarAlgebra A] (B : NonUnitalStarSubalgebra ℂ A)
    (hB : IsClosed (B : Set A))
    (hsep : SeparatesOn (B : Set A) (insert 0 (pureStates A)))
    (h : SeparableSpace B ∨ SeparableSpace (A ⧸ B.toNonUnitalSubalgebra.toSubmodule)) :
    B = ⊤ :=
  theorem_1_2 A B hB hsep h

example (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (hB : IsClosed (B : Set A)) (hsep : SeparatesOn (B : Set A) (pureStates A))
    (a : A) (ha : IsSelfAdjoint a) : a ∈ B ↔ IsSeparable (rightOrbit B a) :=
  corollary_1_3 A B hB hsep a ha
end

#print PureSW.BetaPhase
#print PureSW.FreqJointPoint
#check PureSW.stable_of_beta_exclusion
#check PureSW.BetaSource.phase
#check PureSW.BetaSource.eliminate
#check PureSW.BetaSource.exclude
#check PureSW.BetaSource.fixed_of_phase
#check PureSW.BetaSource.phase_estimate
#check PureSW.BetaSource.packet_estimate
#check PureSW.BetaSource.rad_fejer_spin
#check PureSW.azPacketLower
#check PureSW.StandardModular.rad_packet_commute
#check PureSW.BetaSource.freq_symmetric
#check PureSW.BetaSource.second
#check PureSW.FreqSecond.center
#check PureSW.StandardModular.full_beta
#check PureSW.StandardModular.expect_mix_control

#print PureSW.MainStatement
#print PureSW.SeparableCase
#print PureSW.FactorInputs
#print PureSW.SmallFiber
#print PureSW.HasTraceVector
#print PureSW.NoTraceStep
#print PureSW.HasRetraction
#print PureSW.LargeFlatStep
#print PureSW.AbelianFlat
#print PureSW.RightTrace
#print PureSW.TracialCorner
#print PureSW.CentralizingDiagonal
#print PureSW.UniformReach
#print PureSW.DenseUnitaryProducts
#print PureSW.HomogeneousStates
#print PureSW.CentralizingFamily
#check PureSW.quantitative_join
#check PureSW.iso_from_states
#check PureSW.products_of_states
#check PureSW.diagonal_of_family
#check PureSW.no_centralizing_family
#check PureSW.retraction_of_homogeneity
#print PureSW.ShiftGeneration
#print PureSW.CyclicShift
#check PureSW.weak_limit_maps
#check PureSW.shifted_mean
#check PureSW.invariant_compression
#check PureSW.cyclic_commute
#check PureSW.retract_from_shift
#check PureSW.exclude_cyclic_shift
#check PureSW.remaining_obstruction
#print PureSW.RestrictionFamily
#print PureSW.HasCentralizedMASA
#print PureSW.SeparatingUnit
#print PureSW.SeparatingFactorMASA
#check PureSW.reflection_distance
#check PureSW.blend_limit
#check PureSW.blend_closure
#check PureSW.centralizing_diagonal_unique
#check PureSW.varying_extensions
#check PureSW.exclude_centralizing_diagonal
#check PureSW.exclude_centralizing_family
#check PureSW.transfer_column
#check PureSW.transfer_contraction
#check PureSW.transfer_intertwiner
#check PureSW.dense_links
#check PureSW.norm_continuous_of_links
#check PureSW.every_extension_continuous
#check PureSW.exclude_any_family
#check PureSW.approximate_pure_action
#check PureSW.resolved_slack
#check PureSW.extension_on_levels
#check PureSW.extension_of_family
#check PureSW.exclude_restriction_family
#check PureSW.masa_projection_test
#check PureSW.pull_masa
#check PureSW.diagonal_from_cyclic_factor
#check PureSW.restriction_from_masa
#check PureSW.no_trace_of_masa
#check PureSW.core_of_masa
#check PureSW.main_of_masa
#print PureSW.NormalDiagonal
#print PureSW.NormalDiagonalStep
#check PureSW.peak_isometric
#check PureSW.realize_amplified
#check PureSW.realize_diagonal
#check PureSW.diagonal_of_expectation
#check PureSW.separating_of_normal
#check PureSW.no_trace_of_normal
#check PureSW.core_of_normal
#check PureSW.main_of_normal
#print PureSW.LocalCutProperty
#print PureSW.LocalFactorCuts
#print PureSW.CutError
#print PureSW.ApproximateCuts
#print PureSW.DetectCuts
#print PureSW.UniformCutDetection
#print PureSW.PairedActions
#print PureSW.RealImage
#print PureSW.StableVec
#print PureSW.BalancedPairs
#print PureSW.PairSymmetry
#print PureSW.CornerTraceVector
#check PureSW.cut_sequence
#check PureSW.stage_converges
#check PureSW.stable_projection
#check PureSW.vanish_of_projections
#check PureSW.maximal_cuts
#check PureSW.masa_of_local
#check PureSW.main_of_local
#check PureSW.pinch_perturb
#check PureSW.finite_pinch
#check PureSW.approx_of_detect
#check PureSW.normal_of_detect
#check PureSW.core_of_detect
#check PureSW.main_of_detect
#check PureSW.stable_mean
#check PureSW.signal_bound
#check PureSW.pair_gap
#check PureSW.selfadj_pair
#check PureSW.close_slices
#check PureSW.proj_of_pair
#check PureSW.detect_of_balanced
#check PureSW.no_trace_of_pairs
#check PureSW.core_of_pairs
#check PureSW.main_of_pairs
#check PureSW.exclude_commutant_trace_corner
#check PureSW.realImage_exact
#print PureSW.MvNInfiniteSupply
#print PureSW.StandardPairSymmetry
#print PureSW.AzRecovery
#print PureSW.StandardModular
#print PureSW.StableAbelian
#check PureSW.mvn_finite_right_trace
#check PureSW.mvn_tracial_corner
#check PureSW.mvn_inputs_infinite
#check PureSW.mvn_inputs_double_infinite
#check PureSW.mvn_no_trace_of_infinite
#check PureSW.StableVec.paired_columns
#check PureSW.pair_symmetry_of_standard
#check PureSW.solve_planeEquation
#check PureSW.azCalculus_exists
#check PureSW.azConjugate
#check PureSW.PlaneData.mirror_mem
#check PureSW.standard_modular
#check PureSW.stable_expectation
#check PureSW.StandardModular.center_sa_iff
#check PureSW.no_trace_of_stable_abelian
#check PureSW.core_of_stable_abelian
#check PureSW.main_of_stable_abelian
#check PureSW.partition_distance
#check PureSW.orthogonal_norm
#check PureSW.supports_of_centralizer
#check PureSW.lock_centralizer
#check PureSW.narrow_vectors
#check PureSW.reach_rigidity
#check PureSW.reach_of_products
#check PureSW.exclude_uniform_diagonal
#check PureSW.exclude_homogeneous
#check PureSW.no_trace_iff_main
#check PureSW.core_after_large
#check PureSW.local_after_large
#check PureSW.exclude_trace_corner
#check PureSW.right_of_left
#check PureSW.small_right_rigidity
#check PureSW.obstruction_conditions
#check PureSW.controlled_vector
#check PureSW.main_after_large
#check PureSW.large_flat_step
#check PureSW.forced_small
#check PureSW.exclude_supply
#check PureSW.dense_balanced
#check PureSW.adapted_approx
#check PureSW.separate_join
#check PureSW.pair_domination
#check PureSW.main_after_trace
#check PureSW.core_after_trace
#check PureSW.small_no_trace
#check PureSW.small_trace_rigidity
#check PureSW.central_retract
#check PureSW.trace_lift_small
#check PureSW.all_vector_extensions
#check PureSW.trace_central_extension
#check PureSW.weak_fixed
#check PureSW.main_of_two_steps
#check PureSW.core_of_two_steps
#check PureSW.small_fiber_factors
#check PureSW.large_fiber_disjoint
#check PureSW.retract_rigidity
#check PureSW.main_of_rigidity_flat
#check PureSW.core_of_rigidity_flat
#check PureSW.main_of_center_flat
#check PureSW.proper_diffuse_factor
#check PureSW.copies_shift_model
#check PureSW.disjoint_of_central
#check PureSW.disjoint_of_nonseparable
#check PureSW.norm_or_disjoint
#check PureSW.norm_branch_of_flat
#check PureSW.main_of_extension_step
#check PureSW.proper_factor
#check PureSW.spectral_diagonal
#check PureSW.orbit_dense_shift
#check PureSW.dense_of_shift
#check PureSW.main_of_factor_data
#check PureSW.core_of_factor_data
#check PureSW.local_of_factor_data
#check PureSW.diagonal_uniqueness
#check PureSW.Xset_baire
#check PureSW.pure_vs_state
#check PureSW.main_of_core
#check PureSW.main_iff_core
#check PureSW.local_iff_core
#check PureSW.main_iff_local
#check PureSW.reflection
#check PureSW.main_of_separable_B
#check PureSW.irreducible_restriction
#check PureSW.core_of_blocks
#check PureSW.main_of_blocks
#check PureSW.local_of_unital
