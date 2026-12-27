import JabinWang.VortexField

/-!
# The logarithmic stream function on the periodic square

The velocity and the stream function have integrable representatives.
The logarithm is dominated by the sum of the absolute values of the two
radial components. The convention at the pole has no effect on the
distributional identities.
-/

namespace JabinWang.Vortex
open MeasureTheory Real Set

noncomputable def stream (x : Cell 2) := Real.log (squareRadius (displacement x)) / 2

theorem stream_measurable : Measurable stream :=
  (radius_continuous.measurable.comp displacement_measurable).log.div_const _

theorem stream_periodic (b : Fin 2 → ℤ) :
    Function.Periodic stream (fun i => (b i : ℝ)) := by
  intro x
  simp only [stream, displacement_periodic b x]

theorem centered_abs_le (s : ℝ) : |centered s| ≤ 1 / 2 :=
  abs_le.mpr ⟨(centered_mem s).1, (centered_mem s).2.le⟩

theorem radius_le_half (x : Cell 2) : squareRadius (displacement x) ≤ 1 / 2 := by
  have hi (i : Fin 2) : displacement x i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (centered_abs_le _) _
  unfold squareRadius
  linarith only [hi 0, hi 1]

theorem stream_bound (x : Cell 2) : |stream x| ≤ |radial 0 x| + |radial 1 x| := by
  let y := displacement x
  let r := squareRadius y
  have hr : 0 ≤ r := radius_nonneg y
  have h1 : r ≤ 1 := (radius_le_half x).trans (by norm_num)
  change |log r / 2| ≤ |y 0 / r| + |y 1 / r|
  rcases hr.eq_or_lt with hz | hpos
  · simp [← hz]
  have hs : √r ≤ |y 0| + |y 1| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    change y 0 ^ 2 + y 1 ^ 2 ≤ _
    linarith only [show 0 ≤ 2 * |y 0| * |y 1| by positivity]
  have ht : 0 < √r := by positivity
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (log_nonpos hpos.le h1) (by norm_num)),
    ← log_sqrt hpos.le, ← log_inv, abs_div, abs_div, abs_of_pos hpos, ← add_div]
  refine (log_le_sub_one_of_pos (inv_pos.mpr ht)).trans
    ((sub_le_self _ zero_le_one).trans ((le_div_iff₀ hpos).mpr ?_))
  calc
    (√r)⁻¹ * r = √r := by
      rw [inv_mul_eq_div, div_eq_iff ht.ne', ← sq, Real.sq_sqrt hpos.le]
    _ ≤ _ := hs

theorem stream_integrable : Integrable stream (torusVolume 2) :=
  ((radial_lines 0).integrable.abs.add (radial_lines 1).integrable.abs).mono'
    stream_measurable.aestronglyMeasurable (ae_of_all _ stream_bound)

theorem centered_ne_zero : ∀ᵐ y ∂volume, centered y ≠ 0 := by
  have hc : (range (fun m : ℤ => (m : ℝ))).Countable := countable_range _
  rw [ae_iff]
  refine measure_mono_null ?_ (hc.measure_zero volume)
  intro y hy
  have he : centered y = 0 := not_ne_iff.mp hy
  refine ⟨⌊y + 1 / 2⌋, ?_⟩
  unfold centered Int.fract at he
  linarith only [he]

end JabinWang.Vortex
