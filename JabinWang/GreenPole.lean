import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Horizontal periodization and removal of the central simple pole
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open scoped Topology Real

noncomputable section

variable {z : ℂ}

/-- The unit-period meromorphic profile, assigned value zero at the pole. -/
def line (z : ℂ) := (π : ℂ) * cot (π * z)

@[simp] theorem line_zero : line 0 = 0 := by simp [line, cot]

@[simp] theorem line_neg (z : ℂ) : line (-z) = -line z := by
  simp [line, cot, div_neg]

@[simp] theorem line_add_one (z : ℂ) : line (z + 1) = line z := by
  simp [line, cot, mul_add, cos_add_pi, sin_add_pi]

theorem sine_zero (hz : sin (π * z) = 0) : ∃ n : ℤ, z = n := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hz
  exact ⟨n, mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (hn.trans (mul_comm _ _))⟩

theorem sine_ne (h : ‖z‖ < 1) (hz : z ≠ 0) : sin (π * z) ≠ 0 := by
  intro hs
  obtain ⟨n, rfl⟩ := sine_zero hs
  have hn : n ≠ 0 := fun e => hz (by rw [e, Int.cast_zero])
  rw [norm_intCast] at h
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact (not_le.mpr h) this

theorem differentiableAt_line (hs : sin (π * z) ≠ 0) : DifferentiableAt ℂ line z := by
  unfold line cot
  fun_prop (disch := assumption)

private def sineSlope := dslope (fun w : ℂ => sin (π * w)) 0

private theorem slope_zero : sineSlope 0 = π := by
  have h := (Complex.hasDerivAt_sin ((π : ℂ) * 0)).comp (0 : ℂ)
    ((hasDerivAt_id' (0 : ℂ)).const_mul (π : ℂ))
  rw [sineSlope, dslope_same]
  simpa [Function.comp_def] using h.deriv

private theorem slope_eq (hz : z ≠ 0) : sineSlope z = sin (π * z) / z := by
  simp [sineSlope, dslope_of_ne _ hz, slope_def_field]

private def scaled (w : ℂ) := (π : ℂ) * cos (π * w) / sineSlope w

private theorem scaled_zero : scaled 0 = 1 := by
  simp [scaled, slope_zero, Real.pi_ne_zero]

private theorem scaled_even (w : ℂ) : scaled (-w) = scaled w := by
  by_cases h : w = 0
  · simp [h]
  simp [scaled, slope_eq h, slope_eq (neg_ne_zero.mpr h)]

private theorem scaled_diff : DifferentiableOn ℂ scaled (Metric.ball 0 1) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds _ one_pos
  have hs : DifferentiableOn ℂ sineSlope (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope h0).mpr (by fun_prop)
  refine DifferentiableOn.div (by fun_prop) hs ?_
  intro w hw
  by_cases h : w = 0
  · rw [h, slope_zero]
    exact ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [slope_eq h]
  exact div_ne_zero (sine_ne (by simpa using hw) h) h

private theorem deriv_scaled_zero : deriv scaled 0 = 0 := by
  have hd := (scaled_diff.differentiableAt (Metric.ball_mem_nhds _ one_pos)).hasDerivAt
  have hc := hd.comp_of_eq (0 : ℂ) (hasDerivAt_id' (0 : ℂ)).neg (by simp)
  have h : HasDerivAt scaled (deriv scaled 0 * -1) 0 := by
    simpa only [Function.comp_def, Pi.neg_apply, scaled_even] using hc
  have h' := hd.unique h
  linear_combination h' / 2

/-- Subtracting the principal part also gives the correct removable value at zero. -/
theorem analyticAt_regularLine (h : ‖z‖ < 1) :
    AnalyticAt ℂ (fun w => line w - w⁻¹) z := by
  have he : (fun w => line w - w⁻¹) = dslope scaled 0 := by
    funext w
    by_cases hw : w = 0
    · simp [hw, deriv_scaled_zero]
    rw [dslope_of_ne _ hw, slope_def_field, scaled_zero, sub_zero, scaled, slope_eq hw,
      line, cot, div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    ring_nf
    field_simp
  rw [he]
  have hd := (Complex.differentiableOn_dslope
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)).mpr scaled_diff
  exact hd.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using h))

end

end SquareGreen

end JabinWang
