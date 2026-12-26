import JabinWang
import Checks.PairIndex
import Checks.Theorem4
import Checks.Theorem1
import Checks.Theorem1Fields
import Checks.Theorem1Weak
import Checks.ExceptionalTime
import Checks.EntropyLimits
import Checks.JointRepresentative
import Checks.TorusApproximation
import Checks.WeakTimeBalance

/-!
# Boundary cases and proof dependencies

Run with `lake test`. The examples keep the exceptional label, the empty
word and the diagonal in the probability estimate visible.
-/

namespace JabinWang.Checks
open MeasureTheory

example : (effective 2 0).card = 1 := by decide
example : (effective 2 1).card = 0 := by decide
example : (effective 2 2).card = 2 := by decide
example : (admissible (0 : Fin 2) 1).card = 1 := by decide

/-- A test kernel supported on the diagonal. -/
noncomputable def diagonal (z y : ℝ) : ℝ := if y = z then 1 else 0

/-- For an atomless law, the kernel is zero almost everywhere under the
product law and centered in every row. With a single particle its exponential
integral is `exp 1`, exceeding the constant at `B = 0`. This explains the
separate diagonal hypothesis in `theorem3_eq22`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Measurable (Function.uncurry diagonal) ∧
    (∀ᵐ u ∂μ.prod μ, |diagonal u.1 u.2| ≤ 0) ∧
    (∀ z, ∫ y, diagonal z y ∂μ = 0) ∧
    theorem3Constant 0 <
      ∫ x, Real.exp (interactionEnergy diagonal (0 : Fin 1) x) ∂(Measure.pi fun _ => μ) := by
  have h (z : ℝ) : ∀ᵐ y ∂μ, y ≠ z := by
    simp [ae_iff]
  have hm : Measurable (Function.uncurry diagonal) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
      measurable_const measurable_const
  refine ⟨hm, ?_, ?_, ?_⟩
  · have hs : MeasurableSet {u : ℝ × ℝ | |diagonal u.1 u.2| ≤ 0} :=
      measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards with z
    filter_upwards [h z] with y hy
    simp [diagonal, hy]
  · intro z
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h z] with y hy
    exact if_neg hy
  · have hlt := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    simp only [interactionEnergy, Fin.sum_univ_one]
    norm_num [diagonal, theorem3Constant]
    linarith

#print axioms JabinWang.choose_le_exp_div
#print axioms JabinWang.card_positiveTuple
#print axioms JabinWang.card_multiplicity_eq_factorial
#print axioms JabinWang.sum_multinomial
#print axioms JabinWang.card_effective_le_exp
#print axioms JabinWang.interactionEnergy_exp_bound
#print axioms JabinWang.theorem3_eq22
#print axioms JabinWang.integral_pairProduct_zero
#print axioms JabinWang.card_rightWords_le_exp
#print axioms JabinWang.pairWeight_real_le
#print axioms JabinWang.integral_pairSum_pow_eq
#print axioms JabinWang.meanInteraction_moment_le
#print axioms JabinWang.propositions4_5
#print axioms JabinWang.theorem4_of_envelope
#print axioms JabinWang.theorem4
#print axioms JabinWang.entropy_inequality_densities_of_memLp
#print axioms JabinWang.withDensity_productDensity
#print axioms JabinWang.entropy_balance_of_weak_identities
#print axioms JabinWang.score_budget_of_energy_bounds
#print axioms JabinWang.meanSquare_rowFluctuation_le
#print axioms JabinWang.abs_pairAverage_le_of_growth
#print axioms JabinWang.integral_gronwall
#print axioms JabinWang.theorem1_of_weak_identities
#print axioms JabinWang.scoreEnergy_sub_eq_integral_spatialFisher
#print axioms JabinWang.particle_energy_bound
#print axioms JabinWang.LpGrowth.div_density
#print axioms JabinWang.tensorKernel_spec
#print axioms JabinWang.hessian_column_zero
#print axioms JabinWang.abs_scoreFluctuation_le
#print axioms JabinWang.InteractionFields.reduction
#print axioms JabinWang.WeakFieldStep.toEntropyStep
#print axioms JabinWang.theorem1_of_field_identities
#print axioms JabinWang.WeakTesting.extend
#print axioms JabinWang.hasDerivAt_log_productDensity
#print axioms JabinWang.hasDerivAt_log_productDensity_update
#print axioms JabinWang.integral_log_product_transport
#print axioms JabinWang.LogTestClosure.of_marginals
#print axioms JabinWang.LogTestClosure.test
#print axioms JabinWang.LogTestClosure.laplacian
#print axioms JabinWang.bounded_divergence_limit
#print axioms JabinWang.DensityDivergencePairing.score
#print axioms JabinWang.DoubleDivergenceFree.column
#print axioms JabinWang.InteractionFields.Bounds.of_double_divergence
#print axioms JabinWang.periodic_jump_by_parts
#print axioms JabinWang.periodicJump_weak_divergence
#print axioms JabinWang.periodicJump_quadratic
#print axioms JabinWang.hasDerivAt_weighted_log_gradient
#print axioms JabinWang.matrixAction_limit
#print axioms JabinWang.matrixAction_eq
#print axioms JabinWang.empiricalRowMean_offDiagonal
#print axioms JabinWang.integrated_interaction
#print axioms JabinWang.WeakLiouvilleStep.toWeakFieldStep
#print axioms JabinWang.theorem1_of_weak_testing
#print axioms JabinWang.entropy_gronwall_ae
#print axioms JabinWang.le_of_ae_le_Icc
#print axioms JabinWang.WeakTimeBalance.endpoints
#print axioms JabinWang.WeakPartial.mollify
#print axioms JabinWang.smoothSeq_ae
#print axioms JabinWang.TorusLogRegularity.closure
#print axioms JabinWang.EntropySolutionOnTests.weakSteps
#print axioms JabinWang.particleEntropy_intervalIntegrable
#print axioms JabinWang.theorem1_of_ae_weak_testing
#print axioms JabinWang.theorem1_torus_ae
#print axioms JabinWang.theorem1_torus
#print axioms JabinWang.EntropySolutionOnTests.spaceTime
#print axioms JabinWang.entropy_weighted_limit
#print axioms JabinWang.smoothSeq_exp_bound
#print axioms JabinWang.smoothSeq_weighted
#print axioms JabinWang.HasLocalExpMoment.of_periodic_lpGrowth
#print axioms JabinWang.TorusReferenceMoments.of_growth
#print axioms JabinWang.time_bound_of_trace
#print axioms JabinWang.WeakPartial.log
#print axioms JabinWang.WeakPartial.div
#print axioms JabinWang.TorusReferenceMoments.log
#print axioms JabinWang.entropy_of_periodic_test_bound
#print axioms JabinWang.EntropyTraces.lowerSemicontinuousOn
#print axioms JabinWang.EntropyTraces.extend
#print axioms JabinWang.WeakTimeBalance.exists_trace
#print axioms JabinWang.DistributionalTrace.unique
#print axioms JabinWang.theorem1_torus_moments_ae
#print axioms JabinWang.theorem1_torus_moments
#print axioms JabinWang.theorem1_torus_reference
#print axioms JabinWang.theorem1_torus_test_trace
#print axioms JabinWang.reflectedTime_weak
#print axioms JabinWang.ReferenceTimeEquation.balance
#print axioms JabinWang.ReferenceTimeBalance.paths
#print axioms JabinWang.ReferenceSlab.extendWeak
#print axioms JabinWang.ReferenceSlab.extend
#print axioms JabinWang.JointLiouvilleEquation.balance
#print axioms JabinWang.exists_setwise_density
#print axioms JabinWang.JointWeakBalance.jointLimit
#print axioms JabinWang.JointLimit.continuous
#print axioms JabinWang.JointLimit.unique
#print axioms JabinWang.SlabEquation.data
#print axioms JabinWang.theorem1_slab

end JabinWang.Checks
