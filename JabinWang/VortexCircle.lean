import JabinWang.CoordinateL1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle sections of the planar vortex field

For fixed transverse displacement a, the absolute value of the singular
component along the circle is |a|/(s²+a²). Its integral is bounded by π,
independently of how close the section is to the origin. The zero
section is identically zero under the convention for real division.
-/

namespace JabinWang.Vortex
open MeasureTheory Real Set

noncomputable def centered (s : ℝ) : ℝ := Int.fract (s + 1 / 2) - 1 / 2

theorem centered_measurable : Measurable centered :=
  (measurable_id.add_const _).fract.sub_const _

theorem centered_periodic (n : ℤ) : Function.Periodic centered (n : ℝ) := by
  intro s
  simp only [centered, add_right_comm s (n : ℝ), Int.fract_add_intCast]

theorem centered_one : Function.Periodic centered 1 := by simpa using centered_periodic 1

theorem centered_mem (s : ℝ) : centered s ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  unfold centered
  constructor
  · linarith only [Int.fract_nonneg (s + 1 / 2)]
  · linarith only [Int.fract_lt_one (s + 1 / 2)]

theorem centered_eq {s : ℝ} (hs : s ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) : centered s = s := by
  rw [centered, Int.fract_eq_self.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel_right]

theorem integral_centered {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    (∫ s in Ico (0 : ℝ) 1, g s) = ∫ s in Ico (-(1 / 2) : ℝ) (1 / 2), g s := by
  rw [restrict_Ico_eq_restrict_Ioc, restrict_Ico_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  simpa only [zero_add, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
    hg.intervalIntegral_add_eq 0 (-(1 / 2))

noncomputable def sectionValue (a s : ℝ) := a / (centered s ^ 2 + a ^ 2)

theorem section_integrable (a : ℝ) :
    Integrable (sectionValue a) (volume.restrict (Ico 0 1)) := by
  by_cases ha : a = 0
  · rw [ha, show sectionValue 0 = fun _ => 0 by funext r; simp [sectionValue]]
    exact integrable_const _
  have hm : Measurable (sectionValue a) :=
    measurable_const.div ((centered_measurable.pow_const 2).add_const _)
  refine Integrable.of_bound hm.aestronglyMeasurable (|a| / a ^ 2) (ae_of_all _ fun s => ?_)
  rw [sectionValue, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤
    centered s ^ 2 + a ^ 2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero ha) (le_add_of_nonneg_left (sq_nonneg _))

private theorem section_primitive {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun r => arctan (r / a)) (a / (s ^ 2 + a ^ 2)) s := by
  convert ((hasDerivAt_id' s).div_const a).arctan using 1
  field_simp
  ring

theorem section_bound (a : ℝ) : (∫ s in Ico (0 : ℝ) 1, ‖sectionValue a s‖) ≤ π := by
  by_cases ha : a = 0
  · simpa [ha, sectionValue] using Real.pi_pos.le
  have hp : Function.Periodic (fun s => ‖sectionValue a s‖) 1 := by
    intro s
    simp only [sectionValue, centered_one s]
  have he : (∫ s in Ico (0 : ℝ) 1, ‖sectionValue a s‖) =
      ∫ s in (-(1 / 2) : ℝ)..(1 / 2), |a| / (s ^ 2 + |a| ^ 2) := by
    rw [integral_centered hp, intervalIntegral.integral_of_le (by norm_num),
      ← restrict_Ico_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [sectionValue, Real.norm_eq_abs, abs_div, centered_eq hs, sq_abs, abs_of_nonneg
      (by positivity : 0 ≤ s ^ 2 + a ^ 2)]
  have hc : Continuous (fun s => |a| / (s ^ 2 + |a| ^ 2)) :=
    continuous_const.div (by fun_prop) fun _ => by positivity
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => section_primitive (abs_pos.mpr ha) s) (hc.intervalIntegrable _ _)]
  linarith only [arctan_lt_pi_div_two (1 / 2 / |a|), neg_pi_div_two_lt_arctan (-(1 / 2) / |a|)]

end JabinWang.Vortex
