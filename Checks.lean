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
import Checks.Axioms.ExistenceLimit
import Checks.Axioms.Reversible
import Checks.Axioms.Repulsion
import Checks.Axioms.RepulsionChaos
import Checks.Axioms.MarginalSquare
import Checks.Axioms.JointConvolution
import Checks.Axioms.PeriodicGrowth
import Checks.Axioms.PeriodicMarginals
import Checks.Axioms.RepulsionMatched
import Checks.Axioms.SolenoidalPerturbation
import Checks.Axioms.RepulsionSingular
import Checks.Axioms.PeriodicRigidity
import Checks.Axioms.ResolvedParticle
import Checks.Axioms.RepulsionUnique
import Checks.Axioms.CoordinateEntropy
import Checks.Axioms.CoordinateSolutions
import Checks.Axioms.SingleCoordinate
import Checks.Axioms.InitialShear
import Checks.Axioms.Multiplier
import Checks.Axioms.MultiplierExistence
import Checks.Axioms.ShearNonexistence
import Checks.Axioms.ShearExistence
import Checks.Axioms.ShearSpectrum
import Checks.Axioms.ShearCriterion
import Checks.Axioms.ShearChaos
import Checks.Axioms.JointEntropy
import Checks.Axioms.DivergenceLimit
import Checks.Axioms.ShearDimension
import Checks.Axioms.ShearMultiplier
import Checks.Axioms.Theorem1Form
import Checks.Axioms.FormExistence
import Checks.Axioms.FluidStability
import Checks.Axioms.Theorem2Stability
import Checks.Axioms.Theorem2Energy
import Checks.Axioms.Theorem1Stability
import Checks.Axioms.Theorem1Energy
import Checks.Axioms.Theorem1W1
import Checks.Axioms.FirstOrderChaos
import Checks.Axioms.FirstOrderGradients
import Checks.Axioms.GrowingGradients
import Checks.Axioms.TwoModes
import Checks.Axioms.FirstOrderInitial
import Checks.Axioms.NoninteractingGradients
import Checks.Axioms.DiffusionGradients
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
  let required : Array Name := #[
    ``JabinWang.theorem1_closed,
    ``JabinWang.theorem1_endpoints,
    ``JabinWang.theorem1_common_traces,
    ``JabinWang.theorem1_initial,
    ``JabinWang.theorem1_fisher,
    ``JabinWang.corollary1_fisher_rate,
    ``JabinWang.theorem1_marginal_fisher,
    ``JabinWang.corollary1_sobolev_rate,
    ``JabinWang.theorem1_hamiltonian,
    ``JabinWang.theorem1_collision,
    ``JabinWang.theorem1_gradient,
    ``JabinWang.potentialSize_iff_test_bound,
    ``JabinWang.NegSobolev.attained,
    ``JabinWang.proposition2,
    ``JabinWang.proposition2_inverseDistance,
    ``JabinWang.theorem1_lorentz,
    ``JabinWang.theorem1_lorentz_functions,
    ``JabinWang.Checks.LorentzCompression.endpoint,
    ``JabinWang.theorem1_biot_savart,
    ``JabinWang.FormApproximation.of_moments,
    ``JabinWang.FormApproximable.of_memLp,
    ``JabinWang.FormBound.smooth,
    ``JabinWang.FormApproximable.smooth,
    ``JabinWang.FormApproximable.truncations,
    ``JabinWang.FormApproximable.mono,
    ``JabinWang.BoundedDivergence.mean_zero,
    ``JabinWang.BoundedDivergence.correction,
    ``JabinWang.FieldCorrection.smooth_solenoidal,
    ``JabinWang.FieldCorrection.divergence,
    ``JabinWang.FieldApproximable.of_memLp,
    ``JabinWang.FieldApproximable.approximation,
    ``JabinWang.fieldApproximable_iff,
    ``JabinWang.fieldApproximation_iff,
    ``JabinWang.Existence.PopulationLimit.absolute,
    ``JabinWang.Existence.PopulationLimit.varying,
    ``JabinWang.Existence.form_control,
    ``JabinWang.Existence.PopulationLimit.form_varying,
    ``JabinWang.Existence.regular_change,
    ``JabinWang.Existence.driftChange_limit,
    ``JabinWang.Existence.FormSystems.residual_split,
    ``JabinWang.Existence.FormSystems.equation,
    ``JabinWang.Existence.FormSystems.entropy,
    ``JabinWang.proposition1_choice_of_approximation,
    ``JabinWang.proposition1_of_approximation,
    ``JabinWang.Proposition1Solution.theorem1,
    ``JabinWang.proposition1_of_form,
    ``JabinWang.theorem1_from_initial_of_form,
    ``JabinWang.theorem1_from_initial_of_memLp,
    ``JabinWang.theorem1_from_initial_critical,
    ``JabinWang.Checks.ShearBoundary.compressing_div,
    ``JabinWang.Checks.ShearBoundary.nonzero_div,
    ``JabinWang.Checks.ShearBoundary.critical_mem,
    ``JabinWang.Checks.ShearBoundary.compressing_not_multiplier,
    ``JabinWang.Checks.ShearBoundary.cross_data,
    ``JabinWang.Checks.ShearBoundary.critical_existence,
    ``JabinWang.WeakTail.distribution,
    ``JabinWang.WeakTail.integrable,
    ``JabinWang.WeakTail.setIntegral_le,
    ``JabinWang.WeakTail.of_memLp,
    ``JabinWang.WeakTail.power,
    ``JabinWang.LorentzBound.weakTail,
    ``JabinWang.EnergyTest.grid_support,
    ``JabinWang.EnergyTest.absorb,
    ``JabinWang.EnergyTest.weight_step,
    ``JabinWang.EnergyTest.weight_sum,
    ``JabinWang.EnergyTest.pairing,
    ``JabinWang.WeakTail.formBound,
    ``JabinWang.WeakTail.formMultiplier_of_ge,
    ``JabinWang.WeakTail.formMultiplier,
    ``JabinWang.FormMultiplier.of_memLp,
    ``JabinWang.TorusMultiplier.formMultiplier,
    ``JabinWang.FormMultiplier.dominated,
    ``JabinWang.FormBound.density,
    ``JabinWang.TorusWeight.score_sq,
    ``JabinWang.TorusScore.smooth,
    ``JabinWang.TorusScore.integrate,
    ``JabinWang.TorusScore.weak_critical,
    ``JabinWang.DistributionGradient.torusScore,
    ``JabinWang.FisherGradient.form_estimate,
    ``JabinWang.ClosedEntropySolution.form_estimate,
    ``JabinWang.ClosedEntropySolution.form_current,
    ``JabinWang.EndpointSolution.form_current,
    ``JabinWang.theorem1_form,
    ``JabinWang.theorem1_weak_critical,
    ``JabinWang.Shear.form_lift,
    ``JabinWang.Shear.admissible_form,
    ``JabinWang.Shear.form_solution,
    ``JabinWang.Shear.weak_solution,
    ``JabinWang.Shear.weak_speed,
    ``JabinWang.Shear.weak_iff,
    ``JabinWang.Shear.form_moment,
    ``JabinWang.Shear.power_form_iff,
    ``JabinWang.Shear.form_iff,
    ``JabinWang.Shear.power_mem_iff,
    ``JabinWang.Shear.power_endpoint,
    ``JabinWang.Shear.form_iff_universal,
    ``JabinWang.Checks.ShearBoundary.strict_endpoint,
    ``JabinWang.Checks.ShearBoundary.weak_initial,
    ``JabinWang.Checks.ShearBoundary.planar_form,
    ``JabinWang.Checks.ShearBoundary.critical_exponent,
    ``JabinWang.TorusMultiplier.dominated,
    ``JabinWang.Shear.transverse_variation,
    ``JabinWang.Shear.slice_partial,
    ``JabinWang.Shear.slice_variation,
    ``JabinWang.Shear.multiplier_transverse,
    ``JabinWang.Shear.field_multiplier,
    ``JabinWang.Shear.power_lorentz,
    ``JabinWang.Shear.shifted_partial_bound,
    ``JabinWang.Shear.barrier_variation,
    ``JabinWang.Shear.multiplier_moment,
    ``JabinWang.Shear.power_multiplier_iff,
    ``JabinWang.Shear.multiplier_iff,
    ``JabinWang.Shear.field_multiplier_iff,
    ``JabinWang.Shear.profile_multiplier_iff,
    ``JabinWang.Checks.ShearBoundary.planar_separation,
    ``JabinWang.Checks.ShearBoundary.three_regimes,
    ``JabinWang.Shear.logBarrier_source,
    ``JabinWang.Shear.log_pairing,
    ``JabinWang.Shear.log_budget,
    ``JabinWang.Shear.inverse_square,
    ``JabinWang.Shear.critical_occupation,
    ``JabinWang.Shear.admissible_critical,
    ``JabinWang.Shear.critical_solution,
    ``JabinWang.Shear.universal_iff,
    ``JabinWang.Shear.visit_ball,
    ``JabinWang.Shear.domination,
    ``JabinWang.Shear.planar_visit,
    ``JabinWang.Shear.admissible_planar,
    ``JabinWang.Shear.planar_solution,
    ``JabinWang.Shear.low_potential,
    ``JabinWang.Shear.low_solution,
    ``JabinWang.Shear.dimension_iff,
    ``JabinWang.Checks.ShearBoundary.all_planar,
    ``JabinWang.Checks.ShearBoundary.planar_example,
    ``JabinWang.Checks.ShearBoundary.critical_example,
    ``JabinWang.DivergenceEstimate.half_bound,
    ``JabinWang.DivergenceEstimate.row_bound,
    ``JabinWang.DivergenceEstimate.representative,
    ``JabinWang.DivergenceEstimate.action,
    ``JabinWang.DivergenceEstimate.spatial,
    ``JabinWang.DivergenceEstimate.integrated,
    ``JabinWang.DivergenceEstimate.budget,
    ``JabinWang.DivergenceEstimate.estimate,
    ``JabinWang.DivergenceEstimate.bound,
    ``JabinWang.DivergenceEstimate.interval,
    ``JabinWang.DivergenceEstimate.growth_formula,
    ``JabinWang.DivergenceEstimate.limit,
    ``JabinWang.DivergenceEstimate.select,
    ``JabinWang.DivergenceEstimate.compact,
    ``JabinWang.DivergenceEstimate.essential,
    ``JabinWang.DivergenceEstimate.large_viscosity,
    ``JabinWang.EssentialCluster.total_entropy,
    ``JabinWang.EssentialCluster.joint_error,
    ``JabinWang.ClosedTraces.joint_suprema,
    ``JabinWang.Shear.tilted_large_viscosity,
    ``JabinWang.Checks.ShearBoundary.logarithmic_threshold,
    ``JabinWang.RandomLabel.corrected,
    ``JabinWang.RandomLabel.total_tendsto,
    ``JabinWang.RandomLabel.joint,
    ``JabinWang.marginalDensity_l1_le,
    ``JabinWang.marginalError_le_joint,
    ``JabinWang.joint_uniform_le,
    ``JabinWang.ClosedEntropySolution.total_dissipation,
    ``JabinWang.ClosedEntropySolution.total_entropy,
    ``JabinWang.ClosedEntropySolution.all_marginals,
    ``JabinWang.joint_incompressible,
    ``JabinWang.JointEntropyConvergence.marginal,
    ``JabinWang.Shear.Family.joint,
    ``JabinWang.Shear.tilted_joint,
    ``JabinWang.Shear.initial_total,
    ``JabinWang.Shear.tilted_total,
    ``JabinWang.Shear.tilted_distance,
    ``JabinWang.Shear.tilted_no_flow,
    ``JabinWang.Shear.small_joint_counterexample,
    ``JabinWang.Checks.ShearBoundary.joint_threshold,
    ``JabinWang.Shear.family_iff,
    ``JabinWang.Shear.Family.laws,
    ``JabinWang.Shear.Family.compare,
    ``JabinWang.Shear.Family.first_order,
    ``JabinWang.Shear.Family.corollary1,
    ``JabinWang.Shear.Family.uniform,
    ``JabinWang.Shear.uniform_interval,
    ``JabinWang.Shear.Family.uniform_chaos,
    ``JabinWang.Shear.Family.rate,
    ``JabinWang.Shear.Family.sublinear,
    ``JabinWang.Shear.tilted_KL,
    ``JabinWang.Shear.tilted_family_iff,
    ``JabinWang.Shear.tilted_chaos,
    ``JabinWang.Checks.ShearBoundary.sqrt_sublinear,
    ``JabinWang.Checks.ShearBoundary.sqrt_grows,
    ``JabinWang.Checks.ShearBoundary.growing_example,
    ``JabinWang.Shear.speed_of_divergence,
    ``JabinWang.Shear.Truncations.projection,
    ``JabinWang.Shear.Truncations.cluster,
    ``JabinWang.Shear.advection_integral,
    ``JabinWang.Shear.advection_limit,
    ``JabinWang.Shear.Truncations.residual_limit,
    ``JabinWang.Shear.Truncations.equation,
    ``JabinWang.Shear.entropy_of_admissible,
    ``JabinWang.Shear.solution_of_admissible,
    ``JabinWang.Shear.Admissible.transfer,
    ``JabinWang.Shear.unit_of_equation,
    ``JabinWang.Shear.criterion,
    ``JabinWang.Shear.admissible_of_moment,
    ``JabinWang.Shear.admissible_moment_iff,
    ``JabinWang.Shear.power_criterion,
    ``JabinWang.Shear.profile_moment_iff,
    ``JabinWang.Shear.modulated_finite,
    ``JabinWang.Shear.labelled_cosine,
    ``JabinWang.Shear.lifted_cosine,
    ``JabinWang.Shear.modulated_not_lifted,
    ``JabinWang.Shear.modulated_site,
    ``JabinWang.Shear.tilted_finite,
    ``JabinWang.Shear.tilted_site,
    ``JabinWang.Shear.tilted_admissible,
    ``JabinWang.Shear.tilted_speed,
    ``JabinWang.Shear.initial_admissible,
    ``JabinWang.Shear.tilted_threshold,
    ``JabinWang.Checks.ShearBoundary.compression,
    ``JabinWang.Checks.ShearBoundary.compressible,
    ``JabinWang.Checks.ShearBoundary.admissible_kernel,
    ``JabinWang.Checks.ShearBoundary.modulated_data,
    ``JabinWang.Checks.ShearBoundary.modulated_thresholds,
    ``JabinWang.Checks.ShearBoundary.modulated_example,
    ``JabinWang.Existence.Problem.approach,
    ``JabinWang.Existence.Balance.approach,
    ``JabinWang.Existence.Balance.restrict_mass,
    ``JabinWang.Existence.tendsto_of_bind,
    ``JabinWang.Existence.Balance.cluster,
    ``JabinWang.Existence.System.mass_of_time,
    ``JabinWang.Existence.System.Estimates.dissipation,
    ``JabinWang.Existence.PopulationLimit.integral,
    ``JabinWang.Existence.PopulationLimit.projection,
    ``JabinWang.Existence.PopulationLimit.mass,
    ``JabinWang.Existence.System.conditional_balance,
    ``JabinWang.Existence.System.cluster,
    ``JabinWang.Existence.truncate_tail,
    ``JabinWang.Existence.projected_integrable,
    ``JabinWang.Existence.projected_bound,
    ``JabinWang.Existence.PopulationLimit.projected,
    ``JabinWang.Existence.PopulationLimit.projected_varying,
    ``JabinWang.Existence.PopulationLimit.truncated,
    ``JabinWang.Shear.waveC_lap,
    ``JabinWang.Shear.waveS_lap,
    ``JabinWang.Shear.decay,
    ``JabinWang.Shear.measure_fourier,
    ``JabinWang.Shear.map_eq_of_waves,
    ``JabinWang.Shear.spectrum,
    ``JabinWang.Shear.Spectrum.marginals,
    ``JabinWang.Shear.Spectrum.occupation_moment,
    ``JabinWang.Shear.Spectrum.visits,
    ``JabinWang.Shear.multiplier_summable,
    ``JabinWang.Shear.coeff_unique,
    ``JabinWang.Shear.series_pair,
    ``JabinWang.Shear.reconstruct,
    ``JabinWang.Shear.Spectrum.smoothing,
    ``JabinWang.Shear.Spectrum.visit_extend,
    ``JabinWang.Shear.Spectrum.current_extend,
    ``JabinWang.Shear.terminal_current,
    ``JabinWang.Shear.Spectrum.required,
    ``JabinWang.Shear.selection,
    ``JabinWang.Shear.heatDensity_measurable,
    ``JabinWang.Shear.heatMeasure_apply,
    ``JabinWang.Shear.Spectrum.representation,
    ``JabinWang.Shear.Spectrum.visit_eq,
    ``JabinWang.Shear.Spectrum.current_iff,
    ``JabinWang.Shear.admissible_of_equation,
    ``JabinWang.Shear.lifted_iff,
    ``JabinWang.Shear.heatDensity_bound,
    ``JabinWang.Shear.heatMeasure_bound,
    ``JabinWang.Shear.heatMeasure_rescale,
    ``JabinWang.Shear.heatMeasure_integrable_iff,
    ``JabinWang.Shear.admissible_iff,
    ``JabinWang.Checks.ShearBoundary.exposure,
    ``JabinWang.Checks.ShearBoundary.distinct,
    ``JabinWang.randomLabel_pairing,
    ``JabinWang.UniformReference.regular,
    ``JabinWang.UniformReference.flux,
    ``JabinWang.UniformReference.estimate,
    ``JabinWang.Shear.square_lower,
    ``JabinWang.Shear.square_upper,
    ``JabinWang.Shear.square_lap,
    ``JabinWang.Shear.lap_barrier,
    ``JabinWang.Shear.lap_source,
    ``JabinWang.Shear.source_lower,
    ``JabinWang.Shear.source_upper,
    ``JabinWang.Shear.barrier_fatou,
    ``JabinWang.Shear.balance,
    ``JabinWang.Shear.discounted,
    ``JabinWang.Shear.gain,
    ``JabinWang.Shear.occupation,
    ``JabinWang.Shear.moment_of_equation,
    ``JabinWang.Shear.heat_flow,
    ``JabinWang.Shear.realizes_of_moment,
    ``JabinWang.Shear.moment_iff,
    ``JabinWang.Shear.power_integrable_iff,
    ``JabinWang.Shear.initial_moment_value,
    ``JabinWang.Shear.initial_moment_iff,
    ``JabinWang.Shear.initial_speed,
    ``JabinWang.Shear.initial_occupation,
    ``JabinWang.Shear.sharp,
    ``JabinWang.Shear.existence_iff,
    ``JabinWang.Shear.theorem1,
    ``JabinWang.Checks.ShearBoundary.thresholds,
    ``JabinWang.Checks.ShearBoundary.success,
    ``JabinWang.Checks.ShearBoundary.sharp_example,
    ``JabinWang.Shear.power_integrable,
    ``JabinWang.Shear.finite,
    ``JabinWang.Shear.divergence,
    ``JabinWang.Shear.cutoff_integral,
    ``JabinWang.Shear.lap_bound,
    ``JabinWang.Shear.Parallel.no_action,
    ``JabinWang.Shear.weak_heat,
    ``JabinWang.Shear.heat_limit,
    ``JabinWang.Shear.trace_condition,
    ``JabinWang.Shear.initial_lower,
    ``JabinWang.Shear.no_equation,
    ``JabinWang.Shear.initial_finite,
    ``JabinWang.Shear.initial_chaos,
    ``JabinWang.Shear.power_field_mem,
    ``JabinWang.Shear.NoFlow.no_entropy,
    ``JabinWang.Shear.no_flow,
    ``JabinWang.Shear.small_counterexample,
    ``JabinWang.Shear.NoFlow.not_multiplier,
    ``JabinWang.Shear.profile_not_multiplier,
    ``JabinWang.Checks.ShearBoundary.rough,
    ``JabinWang.Checks.ShearBoundary.obstruction,
    ``JabinWang.Checks.ShearBoundary.chaos,
    ``JabinWang.Checks.ShearBoundary.same_system,
    ``JabinWang.Checks.ShearBoundary.free,
    ``JabinWang.CompactEntropySolution.selection_of_absolute,
    ``JabinWang.proposition1_exists_of_multiplier,
    ``JabinWang.proposition1_exchangeable_of_multiplier,
    ``JabinWang.proposition1_choice_of_multiplier,
    ``JabinWang.proposition1_closed_of_multiplier,
    ``JabinWang.proposition1_of_multiplier,
    ``JabinWang.theorem1_from_initial_of_multiplier,
    ``JabinWang.proposition1_family_of_multiplier,
    ``JabinWang.theorem1_family_from_initial_of_multiplier,
    ``JabinWang.theorem1_family_from_relative_of_multiplier,
    ``JabinWang.corollary1_from_initial_of_multiplier,
    ``JabinWang.theorem1_w1_from_initial_of_multiplier,
    ``JabinWang.corollary1_w1_from_initial_of_multiplier,
    ``JabinWang.Proposition1Solution.current,
    ``JabinWang.proposition1_of_absolute,
    ``JabinWang.theorem1_from_initial_of_absolute,
    ``JabinWang.Checks.InitialShear.Current.of_law,
    ``JabinWang.Checks.InitialShear.potential,
    ``JabinWang.Checks.InitialShear.unrestricted_reference,
    ``JabinWang.Checks.InitialShear.weak_current,
    ``JabinWang.Checks.InitialShear.unrestricted,
    ``JabinWang.Checks.InitialShear.unrestricted_rates,
    ``JabinWang.PeriodicTest.magnitude_variation,
    ``JabinWang.TorusMultiplier.centered,
    ``JabinWang.TorusMultiplier.potential,
    ``JabinWang.TorusMultiplier.absolutePotential,
    ``JabinWang.AbsolutePotential.multiplier,
    ``JabinWang.torusMultiplier_iff,
    ``JabinWang.AbsolutePotential.mono,
    ``JabinWang.LorentzBound.multiplier,
    ``JabinWang.coordinate_multiplier,
    ``JabinWang.TorusMultiplier.weighted,
    ``JabinWang.FieldMultiplier.of_top,
    ``JabinWang.FieldMultiplier.of_components,
    ``JabinWang.fieldMultiplier_iff,
    ``JabinWang.Existence.site_integrable,
    ``JabinWang.Existence.site_action,
    ``JabinWang.Existence.siteForm_integral,
    ``JabinWang.Existence.siteFlux_integrand,
    ``JabinWang.Existence.siteFlux_integral,
    ``JabinWang.randomLabel_entropy,
    ``JabinWang.randomLabel_particleKL,
    ``JabinWang.randomLabel_moment,
    ``JabinWang.randomLabel_square,
    ``JabinWang.randomLabel_invariant,
    ``JabinWang.Proposition1Solution.randomLabel_energy,
    ``JabinWang.Proposition1Solution.randomLabel_kl,
    ``JabinWang.JointLimit.eventually_moment,
    ``JabinWang.JointLimit.moment_limit,
    ``JabinWang.average_atTop_of_trace,
    ``JabinWang.JointLimit.moment_average,
    ``JabinWang.Checks.InitialShear.profile_mass,
    ``JabinWang.Checks.InitialShear.profile_entropy,
    ``JabinWang.Checks.InitialShear.site,
    ``JabinWang.Checks.InitialShear.finite,
    ``JabinWang.Checks.InitialShear.kl,
    ``JabinWang.Checks.InitialShear.not_square,
    ``JabinWang.Checks.InitialShear.no_moment,
    ``JabinWang.Checks.InitialShear.evolution,
    ``JabinWang.Checks.InitialShear.Evolution.current,
    ``JabinWang.Checks.InitialShear.Evolution.current_of_solution,
    ``JabinWang.Checks.InitialShear.Evolution.kl,
    ``JabinWang.Checks.InitialShear.Evolution.error,
    ``JabinWang.Checks.InitialShear.Evolution.bounds,
    ``JabinWang.Checks.InitialShear.family,
    ``JabinWang.Checks.InitialShear.Family.chaos,
    ``JabinWang.Checks.InitialShear.Family.weak,
    ``JabinWang.PeriodicFlow.coordinate_profile,
    ``JabinWang.PeriodicFlow.coordinate_pair,
    ``JabinWang.PeriodicFlow.UniformComplement.truncated_pair,
    ``JabinWang.PeriodicFlow.integrable_of_projection,
    ``JabinWang.PeriodicFlow.integrable_single,
    ``JabinWang.PeriodicFlow.CoordinateSolution.integrable,
    ``JabinWang.PeriodicFlow.CoordinateSolution.current,
    ``JabinWang.PeriodicFlow.single_well_posed,
    ``JabinWang.PeriodicFlow.projection_kl,
    ``JabinWang.PeriodicFlow.uniformComplement_of_lift,
    ``JabinWang.Checks.Repulsion.coefficients,
    ``JabinWang.Checks.Repulsion.Transverse.drift,
    ``JabinWang.Checks.Repulsion.nonuniform,
    ``JabinWang.compact_of_prefixes,
    ``JabinWang.PeriodicFlow.zero_on_bounded_projection,
    ``JabinWang.PeriodicFlow.TransverseDrift.tangent,
    ``JabinWang.PeriodicFlow.CoordinateCoefficients.model_add,
    ``JabinWang.PeriodicFlow.coordinate_solution,
    ``JabinWang.PeriodicFlow.CoordinateSolution.identifies,
    ``JabinWang.PeriodicFlow.CoordinateSolution.stable,
    ``JabinWang.PeriodicFlow.CoordinateSolution.equation,
    ``JabinWang.PeriodicFlow.CoordinateSolution.compact,
    ``JabinWang.PeriodicFlow.CoordinateSolution.proposition,
    ``JabinWang.PeriodicFlow.CoordinateSolution.of_potential,
    ``JabinWang.PeriodicFlow.CoordinateSolution.necessary,
    ``JabinWang.PeriodicFlow.CoordinateSolution.existence_iff,
    ``JabinWang.PeriodicFlow.CoordinateSolution.proposition_iff,
    ``JabinWang.PeriodicFlow.coordinate_well_posed,
    ``JabinWang.density_image,
    ``JabinWang.DominatedDensities.formula,
    ``JabinWang.DominatedDensities.pinsker,
    ``JabinWang.DensityImage.entropy,
    ``JabinWang.DensityImage.chain,
    ``JabinWang.DensityImage.loss,
    ``JabinWang.PeriodicFlow.loss_of_projection,
    ``JabinWang.PeriodicFlow.DeterminesEntropy.projection,
    ``JabinWang.PeriodicFlow.retained_iff,
    ``JabinWang.PeriodicFlow.UniformComplement.flat,
    ``JabinWang.PeriodicFlow.UniformComplement.invariant,
    ``JabinWang.PeriodicFlow.UniformComplement.current,
    ``JabinWang.PeriodicFlow.ResolvedPath.uniformComplement,
    ``JabinWang.PeriodicFlow.ResolvedPath.coordinate_contraction,
    ``JabinWang.PeriodicFlow.null_of_coordinates,
    ``JabinWang.PeriodicFlow.potential_current,
    ``JabinWang.ParticleVersion.essential_error,
    ``JabinWang.ParticleVersion.essential_kl,
    ``JabinWang.interval_error_congr,
    ``JabinWang.PeriodicFlow.project_measure,
    ``JabinWang.PeriodicFlow.project_test,
    ``JabinWang.PeriodicFlow.project_fill,
    ``JabinWang.PeriodicFlow.fill_test,
    ``JabinWang.PeriodicFlow.Retained.zero,
    ``JabinWang.PeriodicFlow.resolving_retained,
    ``JabinWang.PeriodicFlow.determines_retained,
    ``JabinWang.PeriodicFlow.DependsOn.partial,
    ``JabinWang.PeriodicFlow.DriftModel.coordinates,
    ``JabinWang.PeriodicFlow.DriftModel.single,
    ``JabinWang.Checks.Repulsion.Transverse.model,
    ``JabinWang.Checks.Repulsion.Transverse.exact,
    ``JabinWang.Checks.Repulsion.Transverse.identifies,
    ``JabinWang.Checks.Repulsion.SharpEvolution.slice,
    ``JabinWang.Checks.Repulsion.SharpEvolution.congr,
    ``JabinWang.Checks.Repulsion.SharpEvolution.traces,
    ``JabinWang.Checks.Repulsion.simultaneous_unique,
    ``JabinWang.Checks.Repulsion.Transverse.all_solutions,
    ``JabinWang.Checks.Repulsion.singular_well_posed,
    ``JabinWang.Checks.Repulsion.TransverseFamily.smooth,
    ``JabinWang.Checks.Repulsion.TransverseFamily.essential_iff,
    ``JabinWang.Checks.Repulsion.TransverseFamily.trace_iff,
    ``JabinWang.Checks.Repulsion.TransverseFamily.interval_iff,
    ``JabinWang.Checks.Repulsion.TransverseFamily.not_little_o,
    ``JabinWang.tendsto_l1_integral_of_small_gaps,
    ``JabinWang.theorem1_resolved,
    ``JabinWang.PeriodicFlow.balance_at_cluster,
    ``JabinWang.PeriodicFlow.axis_bound,
    ``JabinWang.PeriodicFlow.axis_total,
    ``JabinWang.PeriodicFlow.particle_budget,
    ``JabinWang.PeriodicFlow.particle_production,
    ``JabinWang.PeriodicFlow.divergence_smooth,
    ``JabinWang.PeriodicFlow.divergence_work,
    ``JabinWang.PeriodicFlow.Visible.balance,
    ``JabinWang.PeriodicFlow.Selected.projected,
    ``JabinWang.PeriodicFlow.Budget.transfer,
    ``JabinWang.PeriodicFlow.Budget.recover,
    ``JabinWang.PeriodicFlow.Budget.observed_contraction,
    ``JabinWang.PeriodicFlow.ResolvedPath.strong_integral,
    ``JabinWang.PeriodicFlow.ResolvedPath.limit,
    ``JabinWang.PeriodicFlow.Selected.defect_formula,
    ``JabinWang.PeriodicFlow.exact_solution,
    ``JabinWang.PeriodicFlow.ExactSolution.same_gradient,
    ``JabinWang.PeriodicFlow.ExactSolution.identifies,
    ``JabinWang.PeriodicFlow.particle_uniqueness,
    ``JabinWang.PeriodicFlow.smooth_well_posed,
    ``JabinWang.PeriodicFlow.Averaging.adjoint,
    ``JabinWang.PeriodicFlow.Averaging.entropy_upper,
    ``JabinWang.PeriodicFlow.FisherBound.convolve,
    ``JabinWang.PeriodicFlow.FisherBound.score_le,
    ``JabinWang.PeriodicFlow.Path.entropy_balance,
    ``JabinWang.PeriodicFlow.entropySlope_lower,
    ``JabinWang.PeriodicFlow.Resolution.lower,
    ``JabinWang.PeriodicFlow.Budget.regularized,
    ``JabinWang.PeriodicFlow.Budget.reverse_test,
    ``JabinWang.PeriodicFlow.Budget.reverse_zero,
    ``JabinWang.PeriodicFlow.Budget.reverse,
    ``JabinWang.PeriodicFlow.halfSum_entropy,
    ``JabinWang.PeriodicFlow.Budget.average,
    ``JabinWang.PeriodicFlow.Budget.average_production,
    ``JabinWang.PeriodicFlow.Budget.distance,
    ``JabinWang.PeriodicFlow.Budget.rigidity,
    ``JabinWang.PeriodicFlow.Budget.equality,
    ``JabinWang.PeriodicFlow.Budget.contraction,
    ``JabinWang.PeriodicFlow.Budget.unique,
    ``JabinWang.Checks.Repulsion.flat_path,
    ``JabinWang.Checks.Repulsion.uniform_labels,
    ``JabinWang.Checks.Repulsion.Transverse.solution,
    ``JabinWang.Checks.Repulsion.sharp_evolution,
    ``JabinWang.Checks.Repulsion.simultaneous,
    ``JabinWang.Checks.Repulsion.shear_line,
    ``JabinWang.Checks.Repulsion.singular_mem,
    ``JabinWang.Checks.Repulsion.no_density,
    ``JabinWang.Checks.Repulsion.singular_divergence,
    ``JabinWang.Checks.Repulsion.compressible,
    ``JabinWang.Checks.Repulsion.shear_along_particle,
    ``JabinWang.Checks.Repulsion.singular_matched_rates,
    ``JabinWang.Checks.Repulsion.singular_not_little_o,
    ``JabinWang.Checks.Repulsion.singular_threshold,
    ``JabinWang.ClosedEntropySolution.proposition1,
    ``JabinWang.PotentialSize.add,
    ``JabinWang.DivergenceFreeKernel.regularized,
    ``JabinWang.DivergenceFreeKernel.div_add_action,
    ``JabinWang.PeriodicFlow.Equation.flat,
    ``JabinWang.TangentToLaw.pair,
    ``JabinWang.tangent_interaction,
    ``JabinWang.UniformCoordinates.projection,
    ``JabinWang.UniformCoordinates.memLp_lift_iff,
    ``JabinWang.BoundedDivergence.regularized_divergence,
    ``JabinWang.UniformCoordinates.current,
    ``JabinWang.UniformCoordinates.nullCurrent,
    ``JabinWang.Proposition1Solution.add_tangent,
    ``JabinWang.Proposition1Solution.add_solenoidal,
    ``JabinWang.test_variation_square,
    ``JabinWang.variation_of_moment,
    ``JabinWang.Checks.Repulsion.fourth_moment,
    ``JabinWang.Checks.Repulsion.signal_lower,
    ``JabinWang.Checks.Repulsion.marginal_square_upper,
    ``JabinWang.Checks.Repulsion.marginal_entropy_lower,
    ``JabinWang.Checks.Repulsion.marginal_entropy,
    ``JabinWang.Checks.Repulsion.linear,
    ``JabinWang.Checks.Repulsion.linear_error,
    ``JabinWang.Checks.Repulsion.linear_interval,
    ``JabinWang.Checks.Repulsion.matched_rates,
    ``JabinWang.Checks.Repulsion.fixed_not_little_o,
    ``JabinWang.PeriodicFlow.Equation.translate_bound,
    ``JabinWang.PeriodicFlow.Equation.stability,
    ``JabinWang.PeriodicFlow.Equation.unique,
    ``JabinWang.PeriodicFlow.Equation.invariant,
    ``JabinWang.PeriodicFlow.Equation.uniform_one,
    ``JabinWang.PeriodicFlow.Equation.marginal_bounds,
    ``JabinWang.PeriodicFlow.particle_bounds,
    ``JabinWang.RepulsivePotential.uniform_singleton,
    ``JabinWang.RepulsivePotential.unique,
    ``JabinWang.RepulsivePotential.marginal_rates,
    ``JabinWang.PeriodicFlow.of_particles,
    ``JabinWang.PeriodicFlow.of_reversible,
    ``JabinWang.PeriodicFlow.Equation.derivative_convolve,
    ``JabinWang.PeriodicFlow.Equation.path,
    ``JabinWang.PeriodicFlow.slope_forward,
    ``JabinWang.PeriodicFlow.forward_bound,
    ``JabinWang.PeriodicFlow.Path.estimate,
    ``JabinWang.PeriodicFlow.Equation.normSq_le,
    ``JabinWang.PeriodicFlow.centered_slope,
    ``JabinWang.PeriodicFlow.Equation.centered,
    ``JabinWang.PeriodicFlow.Equation.uniform_bound,
    ``JabinWang.RepulsivePotential.divergence_moment,
    ``JabinWang.RepulsivePotential.square_bound,
    ``JabinWang.CompactAverage.average_smooth,
    ``JabinWang.JointPeriodicTest.integral_shift,
    ``JabinWang.PeriodicFlow.grad_convolve,
    ``JabinWang.PeriodicFlow.bump_support,
    ``JabinWang.PeriodicFlow.convolve_approx,
    ``JabinWang.PeriodicFlow.flux_error,
    ``JabinWang.PeriodicFlow.test_limit,
    ``JabinWang.PeriodicFlow.square_of_tests,
    ``JabinWang.PeriodicFlow.centered_square_of_bump,
    ``JabinWang.CoordinateProjection.nested,
    ``JabinWang.CoordinateProjection.energy_diff,
    ``JabinWang.CoordinateProjection.sum_loss,
    ``JabinWang.CoordinateProjection.binomial_bound,
    ``JabinWang.CoordinateProjection.marginal_memLp,
    ``JabinWang.ExchangeableDensity.marginal_square,
    ``JabinWang.ExchangeableDensity.marginal_chiSquare,
    ``JabinWang.ExchangeableDensity.marginal_square_rate,
    ``JabinWang.ExchangeableDensity.marginal_rates,
    ``JabinWang.ExchangeableDensity.pair_eq,
    ``JabinWang.ExchangeableDensity.scaled_pair_marginal,
    ``JabinWang.variation_deficit_sq,
    ``JabinWang.Checks.Repulsion.projection,
    ``JabinWang.Checks.Repulsion.distance_lower,
    ``JabinWang.Checks.Repulsion.marginal_lower,
    ``JabinWang.Checks.Repulsion.interval_bounds,
    ``JabinWang.Checks.Repulsion.slice_iff,
    ``JabinWang.Checks.Repulsion.interval_iff,
    ``JabinWang.Checks.Repulsion.order_iff,
    ``JabinWang.Checks.Repulsion.product_order,
    ``JabinWang.RepulsivePotential.square_le,
    ``JabinWang.RepulsivePotential.force_lower,
    ``JabinWang.RepulsivePotential.balance,
    ``JabinWang.RepulsivePotential.mean_lower,
    ``JabinWang.RepulsivePotential.uniform_upper,
    ``JabinWang.RepulsivePotential.quadratic_upper,
    ``JabinWang.RepulsivePotential.particle_bounds,
    ``JabinWang.Checks.Repulsion.deficit,
    ``JabinWang.Checks.Repulsion.force_bound,
    ``JabinWang.Checks.Repulsion.second,
    ``JabinWang.Checks.Repulsion.laplacian,
    ``JabinWang.Checks.Repulsion.row_variance,
    ``JabinWang.Checks.Repulsion.mean_force,
    ``JabinWang.Checks.Repulsion.mode,
    ``JabinWang.Checks.Repulsion.comparison,
    ``JabinWang.Checks.Repulsion.entropy,
    ``JabinWang.Checks.Repulsion.sharp_family,
    ``JabinWang.Checks.Repulsion.not_little_o,
    ``JabinWang.entropy_deficit,
    ``JabinWang.entropy_deficit_sq,
    ``JabinWang.ParticleTestingData.jointScore,
    ``JabinWang.JointScore.laplacian,
    ``JabinWang.forceSquare_integral,
    ``JabinWang.ReversibleInteraction.equation,
    ``JabinWang.ReversibleInteraction.stationary_test,
    ``JabinWang.ReversibleInteraction.production,
    ``JabinWang.ReversibleInteraction.free_energy,
    ``JabinWang.Proposition1Solution.free_energy,
    ``JabinWang.Proposition1Solution.uniform_energy,
    ``JabinWang.SmoothReference.w1Reference_of_le,
    ``JabinWang.CenteredMode.statistic_comparison,
    ``JabinWang.CenteredMode.tensor_observation,
    ``JabinWang.CenteredMode.tilt_entropy_gap,
    ``JabinWang.CenteredMode.tilt_distance_gap,
    ``JabinWang.weighted_l1_lower,
    ``JabinWang.gradient_lower_scale,
    ``JabinWang.tendsto_of_truncated_sqrt,
    ``JabinWang.tendsto_iff_truncated_sqrt,
    ``JabinWang.Checks.DiffusionGradient.tensor_distance,
    ``JabinWang.Checks.DiffusionGradient.slice_all,
    ``JabinWang.Checks.DiffusionGradient.lower,
    ``JabinWang.Checks.DiffusionGradient.solution,
    ``JabinWang.Checks.DiffusionGradient.gradient_iff,
    ``JabinWang.Checks.DiffusionGradient.sharp_example,
    ``JabinWang.Checks.DiffusionGradient.window_lower,
    ``JabinWang.Checks.DiffusionGradient.window_upper,
    ``JabinWang.Checks.DiffusionGradient.interval_bounds,
    ``JabinWang.Checks.DiffusionGradient.moving_iff,
    ``JabinWang.Checks.DiffusionGradient.slice_iff,
    ``JabinWang.Checks.DiffusionGradient.density_iff,
    ``JabinWang.Checks.DiffusionGradient.critical_orders,
    ``JabinWang.GradientSlab.gradient_errors_eq,
    ``JabinWang.NoninteractingScale.upper,
    ``JabinWang.theorem1_w1_noninteracting_sobolev,
    ``JabinWang.corollary1_w1_noninteracting_gradient_limit,
    ``JabinWang.Checks.TwoModes.solution_zero,
    ``JabinWang.Checks.TwoModes.initial_lower,
    ``JabinWang.Checks.TwoModes.entropy_scale_iff,
    ``JabinWang.Checks.TwoModes.gradient_iff_all,
    ``JabinWang.Checks.TwoModes.gradient_entropy_iff,
    ``JabinWang.Checks.TwoModes.full_order,
    ``JabinWang.proposition1_family,
    ``JabinWang.InitialLaws.w1_family,
    ``JabinWang.theorem1_w1_from_initial,
    ``JabinWang.InitialLaws.weighted_information,
    ``JabinWang.InitialLaws.gradient_limit,
    ``JabinWang.MarginalScale.of_rate,
    ``JabinWang.corollary1_w1_from_initial,
    ``JabinWang.Checks.Parity.constrained_vacuum,
    ``JabinWang.Checks.Parity.relative_cost,
    ``JabinWang.Checks.Parity.proper_marginal,
    ``JabinWang.Checks.Parity.joint_distance,
    ``JabinWang.Checks.Parity.base_centered,
    ``JabinWang.Checks.Parity.equation_zero,
    ``JabinWang.Checks.Parity.rough_limit,
    ``JabinWang.tensor_l1_comparison,
    ``JabinWang.CenteredMode.tensor_lower_all,
    ``JabinWang.tensorPartial_lower,
    ``JabinWang.JointGradient.product_distance,
    ``JabinWang.MarginalGradientEstimates.lower_bounds,
    ``JabinWang.Checks.TwoModes.solution,
    ``JabinWang.Checks.TwoModes.regularity,
    ``JabinWang.Checks.TwoModes.flux,
    ``JabinWang.Checks.TwoModes.initial_rate,
    ``JabinWang.Checks.TwoModes.product_lower,
    ``JabinWang.Checks.TwoModes.gradient_bounds,
    ``JabinWang.Checks.TwoModes.gradient_iff,
    ``JabinWang.Checks.TwoModes.order_iff,
    ``JabinWang.Checks.TwoModes.sharp_example,
    ``JabinWang.theorem1_w1_gradient_bound,
    ``JabinWang.corollary1_w1_gradient_limit,
    ``JabinWang.corollary1_w1_weighted,
    ``JabinWang.corollary1_w1_weighted_information,
    ``JabinWang.Examples.FirstOrderChaos.gradients_exist,
    ``JabinWang.Examples.FirstOrderChaos.gradients,
    ``JabinWang.Checks.Lacunary.initial_lower,
    ``JabinWang.Checks.Lacunary.Slow.order_of_error,
    ``JabinWang.Checks.Lacunary.Slow.scale_condition,
    ``JabinWang.Checks.Lacunary.Slow.selected_limit,
    ``JabinWang.Examples.GrowingGradients.growing,
    ``JabinWang.Examples.GrowingGradients.slow_inputs,
    ``JabinWang.Examples.GrowingGradients.existence,
    ``JabinWang.Examples.GrowingGradients.convergence,
    ``JabinWang.theorem1_w1_marginal_fisher,
    ``JabinWang.corollary1_w1,
    ``JabinWang.theorem1_w1_information_uniform,
    ``JabinWang.corollary1_w1_fisher,
    ``JabinWang.corollary1_w1_sobolev,
    ``JabinWang.GradientSlab.euclidean_sobolev_rate,
    ``JabinWang.corollary1_w1_sobolev_rate,
    ``JabinWang.corollary1_w1_sobolev_growing,
    ``JabinWang.theorem1_w1_family,
    ``JabinWang.corollary1_w1_closed,
    ``JabinWang.theorem1_w1_product,
    ``JabinWang.W1ProductFamily.limit,
    ``JabinWang.W1ProductFamily.rate,
    ``JabinWang.W1Theorem1.law,
    ``JabinWang.corollary1_w1_rate,
    ``JabinWang.corollary1_w1_continuous_rate,
    ``JabinWang.theorem1_w1_information_rate,
    ``JabinWang.Checks.Lacunary.no_uniform_bound,
    ``JabinWang.Checks.Lacunary.equation,
    ``JabinWang.Checks.Lacunary.solution,
    ``JabinWang.Checks.Lacunary.comparison,
    ``JabinWang.Checks.Lacunary.rate,
    ``JabinWang.Checks.Lacunary.limit,
    ``JabinWang.Examples.FirstOrderChaos.beyond_linear,
    ``JabinWang.Examples.FirstOrderChaos.assumptions,
    ``JabinWang.Examples.FirstOrderChaos.quantitative,
    ``JabinWang.Examples.FirstOrderChaos.convergence,
    ``JabinWang.SingularFlow.moving_trace,
    ``JabinWang.SingularFlow.full_reference,
    ``JabinWang.RoughReference.evolution,
    ``JabinWang.theorem1_w1_balance,
    ``JabinWang.theorem1_w1_fisher,
    ``JabinWang.theorem1_w1_uniform,
    ``JabinWang.theorem1_w1,
    ``JabinWang.theorem1_w1_inequality,
    ``JabinWang.theorem1_w1_quadratic,
    ``JabinWang.theorem1_w1_continuous,
    ``JabinWang.theorem1_energy,
    ``JabinWang.theorem1_weak_uniqueness,
    ``JabinWang.theorem1_sobolev_uniqueness,
    ``JabinWang.theorem1_weak_limit,
    ``JabinWang.theorem1_weak_continuous_limit,
    ``JabinWang.Checks.VacuumShear.no_positive_slab,
    ``JabinWang.Checks.VacuumShear.line_uniqueness,
    ``JabinWang.Checks.VacuumShear.line_limit,
    ``JabinWang.integrable_kernel_uniqueness,
    ``JabinWang.theorem2_weak_uniqueness,
    ``JabinWang.theorem2_energy,
    ``JabinWang.theorem2_energy_entropy,
    ``JabinWang.integrable_kernel_limit,
    ``JabinWang.integrable_kernel_continuous_limit,
    ``JabinWang.Checks.VacuumShear.reference,
    ``JabinWang.Checks.VacuumShear.no_floor,
    ``JabinWang.Checks.VacuumShear.rough,
    ``JabinWang.Checks.VacuumShear.flux,
    ``JabinWang.Checks.VacuumShear.uniqueness,
    ``JabinWang.Checks.VacuumShear.limit,
    ``JabinWang.RelativeFlow.identity,
    ``JabinWang.NegSobolev.convolution_gap,
    ``JabinWang.RelativeFlow.comparison,
    ``JabinWang.theorem1_reference_bound,
    ``JabinWang.Checks.RelativeShear.comparison,
    ``JabinWang.Checks.RelativeShear.uniqueness,
    ``JabinWang.SquareGreen.Equation4.stability,
    ``JabinWang.SquareGreen.Equation4.unique,
    ``JabinWang.entropy_quadratic,
    ``JabinWang.LogDensity.square_bounds,
    ``JabinWang.Inviscid.convolution_square,
    ``JabinWang.Fluid.Equation5.mean_conserved,
    ``JabinWang.Fluid.Equation5.galilean,
    ``JabinWang.Fluid.Equation5.unique_of_curl,
    ``JabinWang.Fluid.Equation5.unique,
    ``JabinWang.Fluid.Smooth.maximum,
    ``JabinWang.Fluid.Equation5.curl_bound,
    ``JabinWang.Fluid.Equation5.curl_stability,
    ``JabinWang.Fluid.SmoothVelocity.gradientGap_eq,
    ``JabinWang.Fluid.Equation5.velocityGap_le,
    ``JabinWang.Fluid.Equation5.h1_stability,
    ``JabinWang.Fluid.Equation5.h1_limit,
    ``JabinWang.Fluid.Equation5.same_initial_rate,
    ``JabinWang.Fluid.Equation5.euler_rate,
    ``JabinWang.Checks.TranslatedVortex.unique,
    ``JabinWang.Checks.TranslatedVortex.euler_rate,
    ``JabinWang.Inviscid.EssentialKernel.center,
    ``JabinWang.Inviscid.driftCorrection_one,
    ``JabinWang.Inviscid.restore_velocity,
    ``JabinWang.Inviscid.EssentialKernel.solution,
    ``JabinWang.Inviscid.EssentialKernel.product,
    ``JabinWang.Inviscid.ClosedFamily.product_limit,
    ``JabinWang.theorem2_product_limit,
    ``JabinWang.theorem2_bounded_product_limit,
    ``JabinWang.Inviscid.ClosedFamily.stability_of_particles,
    ``JabinWang.Inviscid.ClosedFamily.stability,
    ``JabinWang.Inviscid.Stability.same,
    ``JabinWang.theorem2_stability,
    ``JabinWang.theorem2_uniqueness,
    ``JabinWang.theorem2_bounded_stability,
    ``JabinWang.particleMean_gap,
    ``JabinWang.particleMean_tendsto,
    ``JabinWang.LogDensity.change_eq,
    ``JabinWang.LogDensity.change_limit,
    ``JabinWang.QuadraticEstimate.comparison,
    ``JabinWang.QuadraticEstimate.convergence,
    ``JabinWang.QuadraticTheorem1.stability_of_particles,
    ``JabinWang.QuadraticTheorem1.uniqueness_of_particles,
    ``JabinWang.ReferenceVersion.product_solutions,
    ``JabinWang.theorem1_stability_of_particles,
    ``JabinWang.theorem1_stability,
    ``JabinWang.theorem1_uniqueness,
    ``JabinWang.empiricalMSE_product,
    ``JabinWang.Fluid.pointRisk_product_law,
    ``JabinWang.TaylorGreen.initial_vorticity,
    ``JabinWang.TaylorGreen.initial_velocity,
    ``JabinWang.TaylorGreen.pointwise_velocity,
    ``JabinWang.tensor_separation,
    ``JabinWang.productDistance_le_marginalErrors,
    ``JabinWang.TaylorGreen.marginal_criterion,
    ``JabinWang.TaylorGreen.maximal_separation,
    ``JabinWang.Examples.euler_separation,
    ``JabinWang.Examples.euler_recovery,
    ``JabinWang.ExchangeableDensity.label_observation,
    ``JabinWang.TaylorGreen.convergence_criterion,
    ``JabinWang.TaylorGreen.rate_criterion,
    ``JabinWang.TaylorGreen.inverse_count_iff,
    ``JabinWang.particleKL_change,
    ``JabinWang.TaylorGreen.quadratic_entropy,
    ``JabinWang.TaylorGreen.approximate_all,
    ``JabinWang.TaylorGreen.joint_limit,
    ``JabinWang.Fluid.Equation5.uniform_particles,
    ``JabinWang.Fluid.ParticleFamily.converges,
    ``JabinWang.Fluid.Equation5.inviscid_limit,
    ``JabinWang.SquareGreen.theorem2_product_vorticity,
    ``JabinWang.SquareGreen.vortex_limit,
    ``JabinWang.TaylorGreen.equation5,
    ``JabinWang.TaylorGreen.density_equation,
    ``JabinWang.TaylorGreen.particles,
    ``JabinWang.LogSine.counterexample,
    ``JabinWang.Checks.logarithmic_gradient_chaos,
    ``JabinWang.NegSobolev.dirac_coefficient,
    ``JabinWang.KellerSegel.Remainder.div_mem_iff,
    ``JabinWang.KellerSegel.obstruction,
    ``JabinWang.Fluid.Equation5.velocityMSE_eq,
    ``JabinWang.Fluid.Equation5.particle_estimates,
    ``JabinWang.Fluid.weak_iff_classical,
    ``JabinWang.Fluid.vorticity_iff_navier_stokes,
    ``JabinWang.Fluid.Equation5.weak_vorticity,
    ``JabinWang.Fluid.Equation5.particles,
    ``JabinWang.Fluid.pressure_solves,
    ``JabinWang.Fluid.pressure_unique,
    ``JabinWang.Fluid.equation4_iff_5,
    ``JabinWang.Fluid.Equation5.recover,
    ``JabinWang.SquareGreen.equation4_shift_iff,
    ``JabinWang.SquareGreen.SignedData.center,
    ``JabinWang.SquareGreen.SignedData.normalize,
    ``JabinWang.SquareGreen.restore_trace,
    ``JabinWang.SquareGreen.vorticityMSE_eq,
    ``JabinWang.SquareGreen.corollary1_signed_vorticity,
    ``JabinWang.SquareGreen.equation4_iff_functionFlux,
    ``JabinWang.SquareGreen.theorem1_vorticity,
    ``JabinWang.SquareGreen.theorem1_vorticity_weak,
    ``JabinWang.SquareGreen.corollary1_vorticity,
    ``JabinWang.SquareGreen.biot_essential,
    ``JabinWang.SquareGreen.theorem2_vorticity,
    ``JabinWang.SquareGreen.kernel_curl,
    ``JabinWang.SquareGreen.biot_curl,
    ``JabinWang.SquareGreen.biot_savart_law,
    ``JabinWang.SquareGreen.correction_curl,
    ``JabinWang.SquareGreen.isCorrection,
    ``JabinWang.SquareGreen.kernel_divergence,
    ``JabinWang.proposition3_subcritical,
    ``JabinWang.theorem3_subcritical,
    ``JabinWang.FairSign.empirical_bound_iff,
    ``JabinWang.FairSign.row_bound_iff,
    ``JabinWang.FairSign.zero_minimum_iff,
    ``JabinWang.FairSign.partition_pairing_sum,
    ``JabinWang.FairSign.critical_lower,
    ``JabinWang.Checks.Parity.critical,
    ``JabinWang.Checks.Parity.sign_transition,
    ``JabinWang.abs_populationInteraction_le,
    ``JabinWang.finiteKL_double_cancellation,
    ``JabinWang.theorem4_deviation,
    ``JabinWang.bounded_deviation_minimum,
    ``JabinWang.Checks.Empirical.diagonal_minimum,
    ``JabinWang.partitionFunction_rate,
    ``JabinWang.partitionLimit_pairings,
    ``JabinWang.theorem4_partition_limit,
    ``JabinWang.Checks.Empirical.diagonal_limit,
    ``JabinWang.proposition3,
    ``JabinWang.theorem4_empirical,
    ``JabinWang.Checks.Empirical.diagonal_partition,
    ``JabinWang.empiricalMSE_le,
    ``JabinWang.corollary1_empirical,
    ``JabinWang.LabelCover.average_KL,
    ``JabinWang.LabelCover.error_le,
    ``JabinWang.rmsMarginalError_le,
    ``JabinWang.ClosedTraces.intervalCoverError_eq,
    ``JabinWang.corollary1_mean,
    ``JabinWang.InitialFamily.rms_growing,
    ``JabinWang.Checks.Labels.exceptional_pair,
    ``JabinWang.Checks.Labels.counterexample,
    ``JabinWang.Checks.Labels.action_lower,
    ``JabinWang.Checks.Labels.moment_eq,
    ``JabinWang.Checks.Labels.persistence,
    ``JabinWang.theorem1_from_initial,
    ``JabinWang.theorem1_family_from_initial,
    ``JabinWang.InitialFamily.inequality,
    ``JabinWang.InitialFamily.growing,
    ``JabinWang.corollary1_from_initial,
    ``JabinWang.corollary1_product_equal,
    ``JabinWang.corollary1_biot_savart,
    ``JabinWang.Checks.Parity.chaos,
    ``JabinWang.Checks.VortexHeat.product_chaos,
    ``JabinWang.theorem1_biot_savart_functions,
    ``JabinWang.Vortex.Correction.no_bounded_skew,
    ``JabinWang.Checks.VortexHeat.estimate,
    ``JabinWang.Checks.SharpHeat.sobolev_example,
    ``JabinWang.remark5_marginal,
    ``JabinWang.remark5_rate,
    ``JabinWang.theorem1_integral,
    ``JabinWang.Examples.theorem1_uniform,
    ``JabinWang.Checks.heat_line_theorem1,
    ``JabinWang.Inviscid.EnergyPath.estimate15,
    ``JabinWang.Inviscid.TestingData.weak_of_current,
    ``JabinWang.theorem2_essential,
    ``JabinWang.Inviscid.TestingData.log_test,
    ``JabinWang.Inviscid.W1Reference.select,
    ``JabinWang.theorem2_lipschitz_functions,
    ``JabinWang.Morrey.centered_weak_one,
    ``JabinWang.lemma5,
    ``JabinWang.lemma5_of_memLp,
    ``JabinWang.Checks.Corner.estimate_all,
    ``JabinWang.lemma5_cell,
    ``JabinWang.lemma5_growth,
    ``JabinWang.Inviscid.LogHessianSlice.scored,
    ``JabinWang.theorem2,
    ``JabinWang.proposition1_exists,
    ``JabinWang.proposition1,
    ``JabinWang.proposition1_exchangeable,
    ``JabinWang.Checks.Parity.singular,
    ``JabinWang.Existence.System.exists_evolution,
    ``JabinWang.Existence.Problem.solve,
    ``JabinWang.Existence.Balance.exists_solution,
    ``JabinWang.theorem2_closed,
    ``JabinWang.theorem2_bounded_closed,
    ``JabinWang.theorem2_weighted_closed,
    ``JabinWang.theorem2_gradient_closed,
    ``JabinWang.Inviscid.WeakSolution.selection,
    ``JabinWang.Inviscid.ClosedFamily.continuous,
    ``JabinWang.Checks.VortexWave.terminal,
    ``JabinWang.Checks.Corner.closed,
    ``JabinWang.theorem2_odd,
    ``JabinWang.theorem2_hessian,
    ``JabinWang.theorem2_bounded_log,
    ``JabinWang.Checks.VortexWave.comparison,
    ``JabinWang.Inviscid.WeightedScoreSlice.lower,
    ``JabinWang.theorem2_quadratic,
    ``JabinWang.theorem2_weighted,
    ``JabinWang.remark6,
    ``JabinWang.remark6_log,
    ``JabinWang.remark6_bounded_log,
    ``JabinWang.Checks.VortexWave.equal_comparison,
    ``JabinWang.Checks.vanishingMode_no_growth,
    ``JabinWang.theorem2_bounded,
    ``JabinWang.Checks.Corner.corner,
    ``JabinWang.Checks.Corner.comparison,
    ``JabinWang.Checks.VortexHeat.exceptional_comparison,
    ``JabinWang.theorem2_smooth,
    ``JabinWang.theorem2_equal,
    ``JabinWang.theorem2_joint,
    ``JabinWang.theorem2_functions,
    ``JabinWang.Checks.VortexHeat.comparison_zero,
    ``JabinWang.Checks.VanishingHeat.linear_in_time,
    ``JabinWang.Checks.VanishingHeat.no_uniform_horizon
  ]
  for decl in required do
    unless roots.contains decl do
      throwError "Missing declaration in the axiom audit: {decl}"
  let (_, audit) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := audit.axioms.filter fun a => !allowed.contains a
  unless extra.isEmpty do
    throwError "Unexpected axioms in the project: {extra}"
  logInfo m!"Audited {roots.size} declarations in {count} modules. Axioms: {audit.axioms}"
