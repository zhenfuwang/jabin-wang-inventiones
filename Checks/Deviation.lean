import Checks.Empirical
import JabinWang.BoundedDeviation

/-!
# A product-null diagonal and the large deviation functional
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology


namespace Checks.Empirical

/-- The variational minimum is insensitive to changes on a null diagonal,
even when the finite partition function is arbitrarily large. -/
theorem diagonal_minimum (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (a : ℝ) :
    deviationInfimum μ (diagonal a) = 0 ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (deviationFunctional μ (diagonal a) ν = 0 ↔ ν = μ)) ∧
    ∀ N, 0 < N → partitionFunction μ (diagonal a) N = Real.exp a := by
  have hb : ∀ᵐ z ∂μ.prod μ, |Function.uncurry (diagonal a) z| ≤ 0 := by
    filter_upwards [(diagonal_partition μ a (N := 1) one_pos).1] with z hz
    exact abs_nonpos_iff.mpr hz
  exact ⟨bounded_deviation_minimum (diagonal_measurable a) (diagonal_centered μ a)
      le_rfl hb (by norm_num),
    fun _ _ => bounded_deviation_eq_zero_iff (diagonal_measurable a) (diagonal_centered μ a)
      le_rfl hb (by norm_num),
    fun _ hN => (diagonal_partition μ a hN).2⟩

end Checks.Empirical

end JabinWang
