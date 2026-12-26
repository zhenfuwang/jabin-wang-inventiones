import JabinWang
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
import Checks.Axioms.TerminalSlice
import Checks.Axioms.SingularTheorem
import Checks.Axioms.Heat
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
