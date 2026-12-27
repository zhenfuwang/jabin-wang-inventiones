import JabinWang
import Examples
import Lean.Util.CollectAxioms
import Checks.PairIndex
import Checks.Theorem4
import Checks.Theorem1
import Checks.Theorem1Fields
import Checks.Theorem1Weak
import Checks.FirstOrder
import Checks.Interior
import Checks.Definition2
import Checks.Extended
import Checks.Compact
import Checks.InfiniteKL
import Checks.ExceptionalTime
import Checks.EntropyLimits
import Checks.JointRepresentative
import Checks.SobolevReference
import Checks.NegativeSobolev
import Checks.Drift.Shear
import Checks.TorusApproximation
import Checks.WeakTimeBalance
import Checks.Axioms.Entropy
import Checks.Axioms.WeakTesting
import Checks.Axioms.Time
import Checks.Axioms.Sobolev
import Checks.Axioms.Kernel
import Checks.Axioms.Transport
import Checks.Axioms.Flux
import Checks.Axioms.SpaceTime
import Checks.Axioms.PairAction
import Checks.Axioms.Particles
import Checks.Axioms.Marginals
import Checks.Axioms.FinitePower
import Checks.Axioms.Transposition
import Checks.Axioms.PowerEstimate
import Checks.Axioms.FirstOrder
import Checks.Axioms.Interior
import Checks.Axioms.ClosedTraces
import Checks.Axioms.LocalEstimate
import Checks.Axioms.Versions
import Checks.Axioms.Definition2
import Checks.Axioms.Extended
import Checks.Axioms.Compact
import Checks.Axioms.ClosedDissipation
import Checks.Axioms.Integral
import Checks.Axioms.Quadratic
import Checks.Axioms.TerminalSlice
import Checks.Axioms.SingularTheorem
import Checks.Axioms.Heat
import Checks.Axioms.Moving
import Checks.Axioms.Compressible
import Checks.Axioms.IntegrableKernel
import Checks.Axioms.AbsoluteInteraction
import Checks.Axioms.UnboundedInteraction
import Checks.Axioms.Gibbs
import Checks.Axioms.GibbsMarginal
import Checks.Axioms.SobolevAction
import Checks.Axioms.Approximation
import Checks.Axioms.EntropyFamily
import Checks.Axioms.Repulsive
import Checks.Axioms.MarginalKL
import Checks.Axioms.Corollary1
import Checks.Axioms.SharpChaos
import Checks.Axioms.ClosedChaos
import Checks.Axioms.Existence
import Checks.Axioms.ParticleExistence
import Checks.Axioms.Proposition1
import Checks.Axioms.FluidStability
import Checks.Axioms.Theorem2Stability
import Checks.Axioms.Theorem2Energy
import Checks.Axioms.Theorem1Stability
import Checks.Axioms.Theorem1Energy
import Checks.Axioms.Theorem1W1
import Checks.Axioms.FirstOrderChaos
import Checks.Axioms.FirstOrderGradients
import Checks.Axioms.GrowingGradients
import Checks.Axioms.RelativeFlow
import Checks.Axioms.FluidRisk
import Checks.Axioms.TaylorGreenMarginals
import Checks.Axioms.TaylorGreenRates
import Checks.Axioms.TaylorGreenLimit
import Checks.Axioms.FluidLimit
import Checks.Axioms.VortexLimit
import Checks.Axioms.TaylorGreen
import Checks.Axioms.LogSine
import Checks.Axioms.KellerSegel
import Checks.Axioms.FluidEstimator
import Checks.Axioms.FluidWeak
import Checks.Axioms.Fluid
import Checks.Axioms.SignedVorticity
import Checks.Axioms.Vorticity
import Checks.Axioms.GreenCurl
import Checks.Axioms.GreenCorrection
import Checks.Axioms.InitialChaos
import Checks.Axioms.DistinguishedPair
import Checks.Axioms.MeanChaos
import Checks.Axioms.Proposition1Nine
import Checks.Axioms.Proposition1Ten
import Checks.Axioms.AllReferences
import Checks.Axioms.Endpoints
import Checks.Axioms.CommonTraces
import Checks.Axioms.Initial
import Checks.Axioms.Fisher
import Checks.Axioms.MarginalFisher
import Checks.Axioms.Applications
import Checks.Axioms.Vortex
import Checks.Axioms.DualNorm
import Checks.Axioms.Proposition2
import Checks.Axioms.Empirical
import Checks.Axioms.Partition
import Checks.Axioms.Deviation
import Checks.Axioms.Sign
import Checks.Axioms.OptimalSquares
import Checks.Axioms.Delort
import Checks.Axioms.Inviscid
import Checks.Axioms.LogHessian
import Checks.Axioms.Morrey
import Checks.Axioms.Weighted
import Checks.Axioms.InviscidClosed
import Checks.Axioms.DelortEquation
import Checks.Axioms.WeakHeat
import Checks.Axioms.Remark5
import Checks.Axioms.TransportMetric
import Checks.Axioms.Functions
import Checks.Axioms.InfiniteKL
import Checks.Axioms.Uniform

/-!
# Boundary cases and proof dependencies

Run with `lake test`. Lake checks proof dependencies in parallel by topic.
The examples cover the exceptional label, the empty word and the
diagonal in the probability estimate.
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

end JabinWang.Checks

/-!
## Check the axioms used by the library, tests and examples

Traverse declarations by module, so private theorems are included.
Use a single visited set across roots, as most proofs depend on a
common part of Mathlib. The same collector powers `#print axioms`.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := env.constants.map₂.foldl (init := #[]) fun ns n _ => ns.push n
  let mut count := 1
  for mod in env.header.modules, data in env.header.moduleData do
    if (`JabinWang).isPrefixOf mod.module || (`Checks).isPrefixOf mod.module ||
        (`Examples).isPrefixOf mod.module then
      roots := roots ++ data.constNames
      count := count + 1
  unless roots.contains ``JabinWang.theorem1_closed &&
      roots.contains ``JabinWang.theorem1_endpoints &&
      roots.contains ``JabinWang.theorem1_common_traces &&
      roots.contains ``JabinWang.theorem1_initial &&
      roots.contains ``JabinWang.theorem1_fisher &&
      roots.contains ``JabinWang.corollary1_fisher_rate &&
      roots.contains ``JabinWang.theorem1_marginal_fisher &&
      roots.contains ``JabinWang.corollary1_sobolev_rate &&
      roots.contains ``JabinWang.theorem1_hamiltonian &&
      roots.contains ``JabinWang.theorem1_collision &&
      roots.contains ``JabinWang.theorem1_gradient &&
      roots.contains ``JabinWang.potentialSize_iff_test_bound &&
      roots.contains ``JabinWang.NegSobolev.attained &&
      roots.contains ``JabinWang.proposition2 &&
      roots.contains ``JabinWang.proposition2_inverseDistance &&
      roots.contains ``JabinWang.theorem1_lorentz &&
      roots.contains ``JabinWang.theorem1_lorentz_functions &&
      roots.contains ``JabinWang.Checks.LorentzCompression.endpoint &&
      roots.contains ``JabinWang.theorem1_biot_savart &&
      roots.contains ``JabinWang.theorem1_w1_gradient_bound &&
      roots.contains ``JabinWang.corollary1_w1_gradient_limit &&
      roots.contains ``JabinWang.corollary1_w1_weighted &&
      roots.contains ``JabinWang.corollary1_w1_weighted_information &&
      roots.contains ``JabinWang.Examples.FirstOrderChaos.gradients_exist &&
      roots.contains ``JabinWang.Examples.FirstOrderChaos.gradients &&
      roots.contains ``JabinWang.Checks.Lacunary.initial_lower &&
      roots.contains ``JabinWang.Checks.Lacunary.Slow.order_of_error &&
      roots.contains ``JabinWang.Checks.Lacunary.Slow.scale_condition &&
      roots.contains ``JabinWang.Checks.Lacunary.Slow.selected_limit &&
      roots.contains ``JabinWang.Examples.GrowingGradients.growing &&
      roots.contains ``JabinWang.Examples.GrowingGradients.slow_inputs &&
      roots.contains ``JabinWang.Examples.GrowingGradients.existence &&
      roots.contains ``JabinWang.Examples.GrowingGradients.convergence &&
      roots.contains ``JabinWang.theorem1_w1_marginal_fisher &&
      roots.contains ``JabinWang.corollary1_w1 &&
      roots.contains ``JabinWang.theorem1_w1_information_uniform &&
      roots.contains ``JabinWang.corollary1_w1_fisher &&
      roots.contains ``JabinWang.corollary1_w1_sobolev &&
      roots.contains ``JabinWang.GradientSlab.euclidean_sobolev_rate &&
      roots.contains ``JabinWang.corollary1_w1_sobolev_rate &&
      roots.contains ``JabinWang.corollary1_w1_sobolev_growing &&
      roots.contains ``JabinWang.theorem1_w1_family &&
      roots.contains ``JabinWang.corollary1_w1_closed &&
      roots.contains ``JabinWang.theorem1_w1_product &&
      roots.contains ``JabinWang.W1ProductFamily.limit &&
      roots.contains ``JabinWang.W1ProductFamily.rate &&
      roots.contains ``JabinWang.W1Theorem1.law &&
      roots.contains ``JabinWang.corollary1_w1_rate &&
      roots.contains ``JabinWang.corollary1_w1_continuous_rate &&
      roots.contains ``JabinWang.theorem1_w1_information_rate &&
      roots.contains ``JabinWang.Checks.Lacunary.no_uniform_bound &&
      roots.contains ``JabinWang.Checks.Lacunary.equation &&
      roots.contains ``JabinWang.Checks.Lacunary.solution &&
      roots.contains ``JabinWang.Checks.Lacunary.comparison &&
      roots.contains ``JabinWang.Checks.Lacunary.rate &&
      roots.contains ``JabinWang.Checks.Lacunary.limit &&
      roots.contains ``JabinWang.Examples.FirstOrderChaos.beyond_linear &&
      roots.contains ``JabinWang.Examples.FirstOrderChaos.assumptions &&
      roots.contains ``JabinWang.Examples.FirstOrderChaos.quantitative &&
      roots.contains ``JabinWang.Examples.FirstOrderChaos.convergence &&
      roots.contains ``JabinWang.SingularFlow.moving_trace &&
      roots.contains ``JabinWang.SingularFlow.full_reference &&
      roots.contains ``JabinWang.RoughReference.evolution &&
      roots.contains ``JabinWang.theorem1_w1_balance &&
      roots.contains ``JabinWang.theorem1_w1_fisher &&
      roots.contains ``JabinWang.theorem1_w1_uniform &&
      roots.contains ``JabinWang.theorem1_w1 &&
      roots.contains ``JabinWang.theorem1_w1_inequality &&
      roots.contains ``JabinWang.theorem1_w1_quadratic &&
      roots.contains ``JabinWang.theorem1_w1_continuous &&
      roots.contains ``JabinWang.theorem1_energy &&
      roots.contains ``JabinWang.theorem1_weak_uniqueness &&
      roots.contains ``JabinWang.theorem1_sobolev_uniqueness &&
      roots.contains ``JabinWang.theorem1_weak_limit &&
      roots.contains ``JabinWang.theorem1_weak_continuous_limit &&
      roots.contains ``JabinWang.Checks.VacuumShear.no_positive_slab &&
      roots.contains ``JabinWang.Checks.VacuumShear.line_uniqueness &&
      roots.contains ``JabinWang.Checks.VacuumShear.line_limit &&
      roots.contains ``JabinWang.integrable_kernel_uniqueness &&
      roots.contains ``JabinWang.theorem2_weak_uniqueness &&
      roots.contains ``JabinWang.theorem2_energy &&
      roots.contains ``JabinWang.theorem2_energy_entropy &&
      roots.contains ``JabinWang.integrable_kernel_limit &&
      roots.contains ``JabinWang.integrable_kernel_continuous_limit &&
      roots.contains ``JabinWang.Checks.VacuumShear.reference &&
      roots.contains ``JabinWang.Checks.VacuumShear.no_floor &&
      roots.contains ``JabinWang.Checks.VacuumShear.rough &&
      roots.contains ``JabinWang.Checks.VacuumShear.flux &&
      roots.contains ``JabinWang.Checks.VacuumShear.uniqueness &&
      roots.contains ``JabinWang.Checks.VacuumShear.limit &&
      roots.contains ``JabinWang.RelativeFlow.identity &&
      roots.contains ``JabinWang.NegSobolev.convolution_gap &&
      roots.contains ``JabinWang.RelativeFlow.comparison &&
      roots.contains ``JabinWang.theorem1_reference_bound &&
      roots.contains ``JabinWang.Checks.RelativeShear.comparison &&
      roots.contains ``JabinWang.Checks.RelativeShear.uniqueness &&
      roots.contains ``JabinWang.SquareGreen.Equation4.stability &&
      roots.contains ``JabinWang.SquareGreen.Equation4.unique &&
      roots.contains ``JabinWang.entropy_quadratic &&
      roots.contains ``JabinWang.LogDensity.square_bounds &&
      roots.contains ``JabinWang.Inviscid.convolution_square &&
      roots.contains ``JabinWang.Fluid.Equation5.mean_conserved &&
      roots.contains ``JabinWang.Fluid.Equation5.galilean &&
      roots.contains ``JabinWang.Fluid.Equation5.unique_of_curl &&
      roots.contains ``JabinWang.Fluid.Equation5.unique &&
      roots.contains ``JabinWang.Fluid.Smooth.maximum &&
      roots.contains ``JabinWang.Fluid.Equation5.curl_bound &&
      roots.contains ``JabinWang.Fluid.Equation5.curl_stability &&
      roots.contains ``JabinWang.Fluid.SmoothVelocity.gradientGap_eq &&
      roots.contains ``JabinWang.Fluid.Equation5.velocityGap_le &&
      roots.contains ``JabinWang.Fluid.Equation5.h1_stability &&
      roots.contains ``JabinWang.Fluid.Equation5.h1_limit &&
      roots.contains ``JabinWang.Fluid.Equation5.same_initial_rate &&
      roots.contains ``JabinWang.Fluid.Equation5.euler_rate &&
      roots.contains ``JabinWang.Checks.TranslatedVortex.unique &&
      roots.contains ``JabinWang.Checks.TranslatedVortex.euler_rate &&
      roots.contains ``JabinWang.Inviscid.EssentialKernel.center &&
      roots.contains ``JabinWang.Inviscid.driftCorrection_one &&
      roots.contains ``JabinWang.Inviscid.restore_velocity &&
      roots.contains ``JabinWang.Inviscid.EssentialKernel.solution &&
      roots.contains ``JabinWang.Inviscid.EssentialKernel.product &&
      roots.contains ``JabinWang.Inviscid.ClosedFamily.product_limit &&
      roots.contains ``JabinWang.theorem2_product_limit &&
      roots.contains ``JabinWang.theorem2_bounded_product_limit &&
      roots.contains ``JabinWang.Inviscid.ClosedFamily.stability_of_particles &&
      roots.contains ``JabinWang.Inviscid.ClosedFamily.stability &&
      roots.contains ``JabinWang.Inviscid.Stability.same &&
      roots.contains ``JabinWang.theorem2_stability &&
      roots.contains ``JabinWang.theorem2_uniqueness &&
      roots.contains ``JabinWang.theorem2_bounded_stability &&
      roots.contains ``JabinWang.particleMean_gap &&
      roots.contains ``JabinWang.particleMean_tendsto &&
      roots.contains ``JabinWang.LogDensity.change_eq &&
      roots.contains ``JabinWang.LogDensity.change_limit &&
      roots.contains ``JabinWang.QuadraticEstimate.comparison &&
      roots.contains ``JabinWang.QuadraticEstimate.convergence &&
      roots.contains ``JabinWang.QuadraticTheorem1.stability_of_particles &&
      roots.contains ``JabinWang.QuadraticTheorem1.uniqueness_of_particles &&
      roots.contains ``JabinWang.ReferenceVersion.product_solutions &&
      roots.contains ``JabinWang.theorem1_stability_of_particles &&
      roots.contains ``JabinWang.theorem1_stability &&
      roots.contains ``JabinWang.theorem1_uniqueness &&
      roots.contains ``JabinWang.empiricalMSE_product &&
      roots.contains ``JabinWang.Fluid.pointRisk_product_law &&
      roots.contains ``JabinWang.TaylorGreen.initial_vorticity &&
      roots.contains ``JabinWang.TaylorGreen.initial_velocity &&
      roots.contains ``JabinWang.TaylorGreen.pointwise_velocity &&
      roots.contains ``JabinWang.tensor_separation &&
      roots.contains ``JabinWang.productDistance_le_marginalErrors &&
      roots.contains ``JabinWang.TaylorGreen.marginal_criterion &&
      roots.contains ``JabinWang.TaylorGreen.maximal_separation &&
      roots.contains ``JabinWang.Examples.euler_separation &&
      roots.contains ``JabinWang.Examples.euler_recovery &&
      roots.contains ``JabinWang.ExchangeableDensity.label_observation &&
      roots.contains ``JabinWang.TaylorGreen.convergence_criterion &&
      roots.contains ``JabinWang.TaylorGreen.rate_criterion &&
      roots.contains ``JabinWang.TaylorGreen.inverse_count_iff &&
      roots.contains ``JabinWang.particleKL_change &&
      roots.contains ``JabinWang.TaylorGreen.quadratic_entropy &&
      roots.contains ``JabinWang.TaylorGreen.approximate_all &&
      roots.contains ``JabinWang.TaylorGreen.joint_limit &&
      roots.contains ``JabinWang.Fluid.Equation5.uniform_particles &&
      roots.contains ``JabinWang.Fluid.ParticleFamily.converges &&
      roots.contains ``JabinWang.Fluid.Equation5.inviscid_limit &&
      roots.contains ``JabinWang.SquareGreen.theorem2_product_vorticity &&
      roots.contains ``JabinWang.SquareGreen.vortex_limit &&
      roots.contains ``JabinWang.TaylorGreen.equation5 &&
      roots.contains ``JabinWang.TaylorGreen.density_equation &&
      roots.contains ``JabinWang.TaylorGreen.particles &&
      roots.contains ``JabinWang.LogSine.counterexample &&
      roots.contains ``JabinWang.Checks.logarithmic_gradient_chaos &&
      roots.contains ``JabinWang.NegSobolev.dirac_coefficient &&
      roots.contains ``JabinWang.KellerSegel.Remainder.div_mem_iff &&
      roots.contains ``JabinWang.KellerSegel.obstruction &&
      roots.contains ``JabinWang.Fluid.Equation5.velocityMSE_eq &&
      roots.contains ``JabinWang.Fluid.Equation5.particle_estimates &&
      roots.contains ``JabinWang.Fluid.weak_iff_classical &&
      roots.contains ``JabinWang.Fluid.vorticity_iff_navier_stokes &&
      roots.contains ``JabinWang.Fluid.Equation5.weak_vorticity &&
      roots.contains ``JabinWang.Fluid.Equation5.particles &&
      roots.contains ``JabinWang.Fluid.pressure_solves &&
      roots.contains ``JabinWang.Fluid.pressure_unique &&
      roots.contains ``JabinWang.Fluid.equation4_iff_5 &&
      roots.contains ``JabinWang.Fluid.Equation5.recover &&
      roots.contains ``JabinWang.SquareGreen.equation4_shift_iff &&
      roots.contains ``JabinWang.SquareGreen.SignedData.center &&
      roots.contains ``JabinWang.SquareGreen.SignedData.normalize &&
      roots.contains ``JabinWang.SquareGreen.restore_trace &&
      roots.contains ``JabinWang.SquareGreen.vorticityMSE_eq &&
      roots.contains ``JabinWang.SquareGreen.corollary1_signed_vorticity &&
      roots.contains ``JabinWang.SquareGreen.equation4_iff_functionFlux &&
      roots.contains ``JabinWang.SquareGreen.theorem1_vorticity &&
      roots.contains ``JabinWang.SquareGreen.theorem1_vorticity_weak &&
      roots.contains ``JabinWang.SquareGreen.corollary1_vorticity &&
      roots.contains ``JabinWang.SquareGreen.biot_essential &&
      roots.contains ``JabinWang.SquareGreen.theorem2_vorticity &&
      roots.contains ``JabinWang.SquareGreen.kernel_curl &&
      roots.contains ``JabinWang.SquareGreen.biot_curl &&
      roots.contains ``JabinWang.SquareGreen.biot_savart_law &&
      roots.contains ``JabinWang.SquareGreen.correction_curl &&
      roots.contains ``JabinWang.SquareGreen.isCorrection &&
      roots.contains ``JabinWang.SquareGreen.kernel_divergence &&
      roots.contains ``JabinWang.proposition3_subcritical &&
      roots.contains ``JabinWang.theorem3_subcritical &&
      roots.contains ``JabinWang.FairSign.empirical_bound_iff &&
      roots.contains ``JabinWang.FairSign.row_bound_iff &&
      roots.contains ``JabinWang.FairSign.zero_minimum_iff &&
      roots.contains ``JabinWang.FairSign.partition_pairing_sum &&
      roots.contains ``JabinWang.FairSign.critical_lower &&
      roots.contains ``JabinWang.Checks.Parity.critical &&
      roots.contains ``JabinWang.Checks.Parity.sign_transition &&
      roots.contains ``JabinWang.abs_populationInteraction_le &&
      roots.contains ``JabinWang.finiteKL_double_cancellation &&
      roots.contains ``JabinWang.theorem4_deviation &&
      roots.contains ``JabinWang.bounded_deviation_minimum &&
      roots.contains ``JabinWang.Checks.Empirical.diagonal_minimum &&
      roots.contains ``JabinWang.partitionFunction_rate &&
      roots.contains ``JabinWang.partitionLimit_pairings &&
      roots.contains ``JabinWang.theorem4_partition_limit &&
      roots.contains ``JabinWang.Checks.Empirical.diagonal_limit &&
      roots.contains ``JabinWang.proposition3 &&
      roots.contains ``JabinWang.theorem4_empirical &&
      roots.contains ``JabinWang.Checks.Empirical.diagonal_partition &&
      roots.contains ``JabinWang.empiricalMSE_le &&
      roots.contains ``JabinWang.corollary1_empirical &&
      roots.contains ``JabinWang.LabelCover.average_KL &&
      roots.contains ``JabinWang.LabelCover.error_le &&
      roots.contains ``JabinWang.rmsMarginalError_le &&
      roots.contains ``JabinWang.ClosedTraces.intervalCoverError_eq &&
      roots.contains ``JabinWang.corollary1_mean &&
      roots.contains ``JabinWang.InitialFamily.rms_growing &&
      roots.contains ``JabinWang.Checks.Labels.exceptional_pair &&
      roots.contains ``JabinWang.Checks.Labels.counterexample &&
      roots.contains ``JabinWang.Checks.Labels.action_lower &&
      roots.contains ``JabinWang.Checks.Labels.moment_eq &&
      roots.contains ``JabinWang.Checks.Labels.persistence &&
      roots.contains ``JabinWang.theorem1_from_initial &&
      roots.contains ``JabinWang.theorem1_family_from_initial &&
      roots.contains ``JabinWang.InitialFamily.inequality &&
      roots.contains ``JabinWang.InitialFamily.growing &&
      roots.contains ``JabinWang.corollary1_from_initial &&
      roots.contains ``JabinWang.corollary1_product_equal &&
      roots.contains ``JabinWang.corollary1_biot_savart &&
      roots.contains ``JabinWang.Checks.Parity.chaos &&
      roots.contains ``JabinWang.Checks.VortexHeat.product_chaos &&
      roots.contains ``JabinWang.theorem1_biot_savart_functions &&
      roots.contains ``JabinWang.Vortex.Correction.no_bounded_skew &&
      roots.contains ``JabinWang.Checks.VortexHeat.estimate &&
      roots.contains ``JabinWang.Checks.SharpHeat.sobolev_example &&
      roots.contains ``JabinWang.remark5_marginal &&
      roots.contains ``JabinWang.remark5_rate &&
      roots.contains ``JabinWang.theorem1_integral &&
      roots.contains ``JabinWang.Examples.theorem1_uniform &&
      roots.contains ``JabinWang.Checks.heat_line_theorem1 do
    throwError "The audit did not include all expected Theorem 1 entry points"
  unless roots.contains ``JabinWang.Inviscid.EnergyPath.estimate15 &&
      roots.contains ``JabinWang.Inviscid.TestingData.weak_of_current &&
      roots.contains ``JabinWang.theorem2_essential &&
      roots.contains ``JabinWang.Inviscid.TestingData.log_test &&
      roots.contains ``JabinWang.Inviscid.W1Reference.select &&
      roots.contains ``JabinWang.theorem2_lipschitz_functions &&
      roots.contains ``JabinWang.Morrey.centered_weak_one &&
      roots.contains ``JabinWang.lemma5 &&
      roots.contains ``JabinWang.lemma5_of_memLp &&
      roots.contains ``JabinWang.Checks.Corner.estimate_all &&
      roots.contains ``JabinWang.lemma5_cell &&
      roots.contains ``JabinWang.lemma5_growth &&
      roots.contains ``JabinWang.Inviscid.LogHessianSlice.scored &&
      roots.contains ``JabinWang.theorem2 &&
      roots.contains ``JabinWang.proposition1_exists &&
      roots.contains ``JabinWang.proposition1 &&
      roots.contains ``JabinWang.proposition1_exchangeable &&
      roots.contains ``JabinWang.Checks.Parity.singular &&
      roots.contains ``JabinWang.Existence.System.exists_evolution &&
      roots.contains ``JabinWang.Existence.Problem.solve &&
      roots.contains ``JabinWang.Existence.Balance.exists_solution &&
      roots.contains ``JabinWang.theorem2_closed &&
      roots.contains ``JabinWang.theorem2_bounded_closed &&
      roots.contains ``JabinWang.theorem2_weighted_closed &&
      roots.contains ``JabinWang.theorem2_gradient_closed &&
      roots.contains ``JabinWang.Inviscid.WeakSolution.selection &&
      roots.contains ``JabinWang.Inviscid.ClosedFamily.continuous &&
      roots.contains ``JabinWang.Checks.VortexWave.terminal &&
      roots.contains ``JabinWang.Checks.Corner.closed &&
      roots.contains ``JabinWang.theorem2_odd &&
      roots.contains ``JabinWang.theorem2_hessian &&
      roots.contains ``JabinWang.theorem2_bounded_log &&
      roots.contains ``JabinWang.Checks.VortexWave.comparison &&
      roots.contains ``JabinWang.Inviscid.WeightedScoreSlice.lower &&
      roots.contains ``JabinWang.theorem2_quadratic &&
      roots.contains ``JabinWang.theorem2_weighted &&
      roots.contains ``JabinWang.remark6 &&
      roots.contains ``JabinWang.remark6_log &&
      roots.contains ``JabinWang.remark6_bounded_log &&
      roots.contains ``JabinWang.Checks.VortexWave.equal_comparison &&
      roots.contains ``JabinWang.Checks.vanishingMode_no_growth &&
      roots.contains ``JabinWang.theorem2_bounded &&
      roots.contains ``JabinWang.Checks.Corner.corner &&
      roots.contains ``JabinWang.Checks.Corner.comparison &&
      roots.contains ``JabinWang.Checks.VortexHeat.exceptional_comparison &&
      roots.contains ``JabinWang.theorem2_smooth &&
      roots.contains ``JabinWang.theorem2_equal &&
      roots.contains ``JabinWang.theorem2_joint &&
      roots.contains ``JabinWang.theorem2_functions &&
      roots.contains ``JabinWang.Checks.VortexHeat.comparison_zero &&
      roots.contains ``JabinWang.Checks.VanishingHeat.linear_in_time &&
      roots.contains ``JabinWang.Checks.VanishingHeat.no_uniform_horizon do
    throwError "The audit did not include all expected Theorem 2 entry points"
  let (_, audit) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := audit.axioms.filter fun a => !allowed.contains a
  unless extra.isEmpty do
    throwError "Unexpected axioms in the project: {extra}"
  logInfo m!"Audited {roots.size} declarations in {count} modules. Axioms: {audit.axioms}"
