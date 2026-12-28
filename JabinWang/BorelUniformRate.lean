import JabinWang.Theorem4Borel

/-!
# The extended moment rate of a uniformly bounded kernel
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace BorelRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → X → ℝ} {B : ℝ≥0∞}

theorem rate_le_of_ae (h : ∀ᵐ x ∂μ, envelope φ x ≤ B) : rate μ φ ≤ B := by
  refine iSup_le fun p => ?_
  have hp : 1 ≤ ENNReal.ofReal p.val := ENNReal.one_le_ofReal.mpr p.property
  have hle : eLpNorm (envelope φ) (ENNReal.ofReal p.val) μ ≤
      eLpNorm (fun _ : X => B) (ENNReal.ofReal p.val) μ := by
    apply eLpNorm_mono_enorm_ae
    simpa only [enorm_eq_self] using h
  rw [eLpNorm_const B (zero_lt_one.trans_le hp).ne' (NeZero.ne μ), measure_univ,
    ENNReal.one_rpow, mul_one, enorm_eq_self] at hle
  exact ENNReal.div_le_of_le_mul (hle.trans (le_mul_of_one_le_right bot_le hp))

/-- An almost surely constant row envelope gives the exact value of the
supremum over all real exponents, also when the constant is infinite. -/
theorem rate_of_constant (h : envelope φ =ᵐ[μ] fun _ => B) : rate μ φ = B := by
  apply le_antisymm (rate_le_of_ae h.le)
  refine le_trans ?_ (integral_le_rate μ φ)
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

theorem rate_le_of_uniform {b : ℝ} (h : ∀ᵐ x ∂μ, ∀ z, |φ x z| ≤ b) :
    rate μ φ ≤ ENNReal.ofReal b := by
  apply rate_le_of_ae
  filter_upwards [h] with x hx
  exact iSup_le fun z => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hx z)

end BorelRows

end JabinWang
