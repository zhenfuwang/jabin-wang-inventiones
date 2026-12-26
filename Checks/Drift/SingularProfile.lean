import JabinWang.ExternalTests
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# An integrable shear profile outside L²

The inverse square root of the fractional part has one singularity
per period. Its value at the integers is zero under Lean's convention
for real powers. The marginal estimates below apply to a shear on the
two-dimensional torus.
-/

namespace JabinWang
open MeasureTheory Set

/-- A periodic lift of the inverse square root on the unit interval. -/
noncomputable def singularProfile (x : ℝ) : ℝ := Int.fract x ^ (-1 / 2 : ℝ)

theorem singularProfile_measurable : Measurable singularProfile :=
  measurable_id.fract.pow_const _

theorem singularProfile_periodic (n : ℤ) : Function.Periodic singularProfile (n : ℝ) := by
  intro x
  simp only [singularProfile, Int.fract_add_intCast]

theorem singularProfile_integrable :
    Integrable singularProfile (volume.restrict (Ico 0 1)) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume := by
    apply intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun x : ℝ => 2 * x ^ (1 / 2 : ℝ))
    · exact continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num)))
    · intro x hx
      convert (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.1.ne')).const_mul 2 using 1
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
      ring
    · exact fun x hx => Real.rpow_nonneg hx.1.le _
  rw [IntegrableOn, restrict_Ioc_eq_restrict_Icc, ← restrict_Ico_eq_restrict_Icc] at hi
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  simp only [singularProfile, Int.fract_eq_self.mpr hx]

/-- Each dyadic interval contributes the same positive mass to the
integral of the reciprocal. A finite integral would force this mass to vanish. -/
private theorem reciprocal_not_integrable :
    ¬ Integrable (fun x : ℝ => x⁻¹) (volume.restrict (Ico 0 1)) := by
  intro hi
  rw [restrict_Ico_eq_restrict_Icc, ← restrict_Ioc_eq_restrict_Icc] at hi
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hl : (1 / 2 : ℝ) < 1 := by norm_num
  have h₀ : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr
      (hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hl.le) le_rfl))
  have h₁ : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mpr
      (hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hp.le) le_rfl))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h₀ h₁
  have hd := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2)
    (fun x : ℝ => x⁻¹) (show (2 : ℝ) ≠ 0 by norm_num)
  simp only [mul_inv, intervalIntegral.integral_const_mul, smul_eq_mul, mul_zero,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hd
  have hpos : 0 < ∫ x : ℝ in (1 / 2)..1, x⁻¹ :=
    intervalIntegral.integral_pos hl
      (continuousOn_id.inv₀ fun _ hx => (hp.trans_le hx.1).ne')
      (fun _ hx => (inv_pos.mpr (hp.trans hx.1)).le)
      ⟨1, right_mem_Icc.mpr hl.le, by norm_num⟩
  linarith only [hadd, hd, hpos]

theorem singularProfile_not_memLp :
    ¬ MemLp singularProfile 2 (volume.restrict (Ico 0 1)) := by
  intro h
  have hi := h.integrable_norm_pow (p := 2) (by decide)
  refine reciprocal_not_integrable (hi.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  simp only [Real.norm_eq_abs, sq_abs, singularProfile, Int.fract_eq_self.mpr hx]
  rw [← Real.rpow_mul_natCast hx.1, show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]

private theorem shear_projection :
    MeasurePreserving (fun x : Cell 2 => x 1) (torusVolume 2) (volume.restrict (Ico 0 1)) := by
  letI : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  rw [torusVolume, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_eval (fun _ : Fin 2 => volume.restrict (Ico (0 : ℝ) 1)) 1

theorem singularProfile_cell_integrable :
    Integrable (fun x : Cell 2 => singularProfile (x 1)) (torusVolume 2) :=
  (shear_projection.integrable_comp singularProfile_measurable.aestronglyMeasurable).mpr
    singularProfile_integrable

theorem singularProfile_cell_not_memLp :
    ¬ MemLp (fun x : Cell 2 => singularProfile (x 1)) 2 (torusVolume 2) := by
  intro h
  apply singularProfile_not_memLp
  rw [← shear_projection.map_eq]
  exact (memLp_map_measure_iff singularProfile_measurable.aestronglyMeasurable
    shear_projection.measurable.aemeasurable).mpr h

end JabinWang
