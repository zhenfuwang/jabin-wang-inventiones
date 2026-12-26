import Checks.LineSingular

/-!
# Exact negative Sobolev norm of the line interaction

The cosine peaks have variation at most two. Pairing with them gives
the matching lower bound for the norm of the horizontal component.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter

private noncomputable def peak (y : ℝ) := (1 + Real.cos (y * (2 * Real.pi))) / 2

private noncomputable def peakDerivative (n : ℕ) (y : ℝ) : ℝ :=
  n * peak y ^ (n - 1) * (-Real.sin (y * (2 * Real.pi)) * (2 * Real.pi) / 2)

private theorem hasDerivAt_peak (n : ℕ) (y : ℝ) :
    HasDerivAt (fun u => peak u ^ n) (peakDerivative n y) y := by
  simpa only [peak, peakDerivative, one_mul] using
    (((((hasDerivAt_id' y).mul_const (2 * Real.pi)).cos).const_add 1).div_const 2).fun_pow n

private theorem peak_variation (n : ℕ) :
    (∫ y in Ico (0 : ℝ) 1, ‖peakDerivative n y‖) ≤ 2 := by
  let a : ℝ := 1 / 2
  have hp (y : ℝ) : 0 ≤ peak y := (linePeak_bounds (fun _ => y)).1
  have hc : Continuous (peakDerivative n) := by unfold peakDerivative peak; fun_prop
  have hleft : (∫ y in (0 : ℝ)..a, ‖peakDerivative n y‖) =
      -(∫ y in (0 : ℝ)..a, peakDerivative n y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num [a] : 0 ≤ a)]
    intro y hy
    have hsin : 0 ≤ Real.sin (y * (2 * Real.pi)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hy.1 (by positivity))
      have h := mul_le_mul_of_nonneg_right hy.2 (by positivity : 0 ≤ 2 * Real.pi)
      unfold a at h
      linarith only [h]
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hp y) _)) (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsin) (by positivity)) (by norm_num)))
  have hright : (∫ y in a..1, ‖peakDerivative n y‖) = ∫ y in a..1, peakDerivative n y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num [a] : a ≤ 1)]
    intro y hy
    have hsin : Real.sin (y * (2 * Real.pi)) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      have h := mul_le_mul_of_nonneg_right hy.1 (by positivity : 0 ≤ 2 * Real.pi)
      have h' := mul_le_mul_of_nonneg_right hy.2 (by positivity : 0 ≤ 2 * Real.pi)
      unfold a at h
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith only [h, h']
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hp y) _))
      (div_nonneg (mul_nonneg (neg_nonneg.mpr hsin) (by positivity)) (by norm_num)))
  have hft (b c : ℝ) : (∫ y in b..c, peakDerivative n y) = peak c ^ n - peak b ^ n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_peak n y)
      (hc.intervalIntegrable _ _)
  rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.norm.intervalIntegrable 0 a)
      (hc.norm.intervalIntegrable a 1), hleft, hright, hft, hft]
  have h0 : peak 0 = 1 := by norm_num [peak]
  have h1 : peak 1 = 1 := by norm_num [peak, Real.cos_two_pi]
  rw [h0, h1, one_pow]
  linarith only [pow_nonneg (hp a) n]

private theorem linePeak_variation (n : ℕ) :
    (∑ j, ∫ x, ‖cellPartial j (fun z => linePeak z ^ n) x‖ ∂torusVolume 2) ≤ 2 := by
  have hder (x : Cell 2) (j : Fin 2) :
      cellPartial j (fun z => linePeak z ^ n) x = peakDerivative n (x 1) * (Pi.single j 1 : Cell 2) 1 := by
    have hh := (hasDerivAt_peak n (x 1)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) 1 x)
    exact congrArg (fun L : Cell 2 →L[ℝ] ℝ => L (Pi.single j 1)) hh.fderiv
  have hc : Continuous (fun y => ‖peakDerivative n y‖) := by unfold peakDerivative peak; fun_prop
  rw [Fin.sum_univ_two]
  simp only [hder, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.single_eq_same,
    mul_zero, norm_zero, integral_zero, zero_add, mul_one]
  rw [← integral_map shear_projection.measurable.aemeasurable hc.aestronglyMeasurable,
    shear_projection.map_eq]
  exact peak_variation n

theorem lineKernel_norm : kernelNorm lineKernel = 1 / 2 := by
  rw [lineKernel_solenoidal.norm_eq]
  refine le_antisymm lineKernel_size.norm_le ?_
  have hm : 1 ≤ negativeNorm lineKernel * 2 := by
    refine le_of_tendsto lineKernel_limit (Eventually.of_forall fun n => ?_)
    exact (le_abs_self _).trans ((lineKernel_mem.test_bound 0 (linePeak_test n)).trans
      (mul_le_mul_of_nonneg_left (linePeak_variation n) (negativeNorm_nonneg _)))
  linarith only [hm]

end JabinWang.Checks
