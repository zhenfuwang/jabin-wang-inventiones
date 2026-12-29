import JabinWang.JFA.Translation
import JabinWang.JFA.LogWeight

/-!
# Two estimates at a small scale

Convolving at radius r incurs an L¹ error of order r. Pointwise the
result is dominated by a multiple of the exponential envelope, with a
factor r to the negative dimension.
-/

namespace JabinWang.JFA
open MeasureTheory Measure Metric Filter Set ContinuousLinearMap
open scoped Convolution
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  {m : Measure E} [m.IsAddHaarMeasure] {r C : ℝ} {q : E → ℝ}

theorem smoothAt_L1 (hi : Integrable q m) (hr : 0 < r) : Integrable (smoothAt m hr q) m :=
  (bump E hr).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hi

theorem Translation.error (h : Translation m q C) (hC : 0 ≤ C)
    (hq : Density m q) (hr : 0 < r) :
    (∫ z, ‖q z - smoothAt m hr q z‖ ∂m) ≤ C * (2*r) := by
  let χ := bump E hr
  let G := fun z y => χ.normed m y * ‖q (z-y) - q z‖
  have hm : Measurable (Function.uncurry G) :=
    (χ.continuous_normed.measurable.comp measurable_snd).mul
      ((hq.measurable.comp (measurable_fst.sub measurable_snd)).sub
        (hq.measurable.comp measurable_fst)).norm
  have hn (z y) : 0 ≤ G z y := mul_nonneg (χ.nonneg_normed _) (norm_nonneg _)
  have hb (y) : (∫ z, G z y ∂m) ≤ χ.normed m y * (C * (2*r)) := by
    unfold G
    rw [integral_const_mul]
    by_cases hy : χ.normed m y = 0
    · simp [hy]
    have hh : y ∈ Function.support (χ.normed m) := hy
    rw [χ.support_normed_eq,mem_ball,dist_zero_right] at hh
    exact mul_le_mul_of_nonneg_left ((h y).trans (mul_le_mul_of_nonneg_left hh.le hC))
      (χ.nonneg_normed _)
  have hi : Integrable (Function.uncurry G) (m.prod m) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun y => (((measurePreserving_sub_right m y).integrable_comp_of_integrable
        hq.integrable).sub hq.integrable).norm.const_mul (χ.normed m y)
    · simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hn _ _)]
      refine (χ.integrable_normed.mul_const (C * (2*r))).mono'
        (hm.stronglyMeasurable.integral_prod_left' (μ := m)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg (fun z => hn z y))]
      exact hb y
  refine (integral_mono (hq.integrable.sub (smoothAt_L1 hq.integrable hr)).norm
    hi.integral_prod_left (fun z => ?_)).trans ?_
  · have he : Integrable (fun y => χ.normed m y * q (z-y)) m :=
      χ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        χ.continuous_normed hq.integrable.locallyIntegrable z
    change ‖q z - ∫ y, χ.normed m y * q (z-y) ∂m‖ ≤ ∫ y, G z y ∂m
    rw [norm_sub_rev]
    have hid : q z = ∫ y, χ.normed m y * q z ∂m := by
      rw [integral_mul_const,χ.integral_normed,one_mul]
    conv_lhs => rhs; rw [hid]
    rw [← integral_sub he (χ.integrable_normed.mul_const _)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun y => by
      dsimp only [G]
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (χ.nonneg_normed _)])
  · simp only [Function.uncurry_apply_pair]
    rw [integral_integral_swap hi]
    refine (integral_mono hi.integral_prod_right (χ.integrable_normed.mul_const _) hb).trans_eq ?_
    rw [integral_mul_const,χ.integral_normed,one_mul]

/-- A dimension and volume dependent constant for the bump estimate. -/
def envelopeFactor (m : Measure E) :=
  1 + (1 / m.real (ball (0:E) 1)) * Real.exp (2 * decay E)

omit [m.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem envelopeFactor_pos (m : Measure E) : 0 < envelopeFactor m := by
  unfold envelopeFactor
  positivity

theorem bump_envelope (hr : 0 < r) (hr1 : r ≤ 1) (x y : E) :
    (bump E hr).normed m (x-y) ≤ envelopeFactor m * (r⁻¹ ^ Module.finrank ℝ E) *
      Real.exp (-decay E * ‖x-y‖) := by
  have hA := envelopeFactor_pos m
  by_cases hz : (bump E hr).normed m (x-y) = 0
  · rw [hz]; positivity
  have hy := bump_support hr hz
  rw [dist_eq_norm_sub'] at hy
  have hl := decay_pos E
  have he : 1 ≤ Real.exp (2 * decay E) * Real.exp (-decay E * ‖x-y‖) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖x-y‖ ≤ 2 by linarith) hl.le]
  have hball : (bump E hr).normed m (x-y) ≤
      1 / m.real (ball (0:E) 1) * (r⁻¹ ^ Module.finrank ℝ E) := by
    have h : (bump E hr).normed m (x-y) ≤ 1 / m.real (closedBall (0:E) r) :=
      (bump E hr).normed_le_div_measure_closedBall_rIn m _
    rw [addHaar_real_closedBall m _ hr.le,div_eq_mul_inv,mul_inv_rev,← inv_pow] at h
    rwa [div_eq_mul_inv,mul_assoc]
  refine hball.trans ((le_mul_of_one_le_right (by positivity) he).trans ?_)
  unfold envelopeFactor
  rw [add_mul,add_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

theorem smoothAt_envelope (hq : Density m q) (hr : 0 < r) (hr1 : r ≤ 1) (x : E) :
    smoothAt m hr q x ≤ envelopeFactor m * (r⁻¹ ^ Module.finrank ℝ E) *
      envelope (lawOfDensity m q) (decay E) x := by
  letI := hq.probability
  have hi := (envelope_finite (lawOfDensity m q) (decay_pos E).le x).const_mul
    (envelopeFactor m * (r⁻¹ ^ Module.finrank ℝ E))
  rw [smoothAt_eq,envelope,← integral_const_mul,hq.integral]
  refine integral_mono (smoothAt_integrable hr hq.integrable.locallyIntegrable x)
    ((hq.weighted _).mp hi) (fun y => ?_)
  rw [smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (bump_envelope hr hr1 x y) (hq.nonneg _)

end
end JabinWang.JFA
