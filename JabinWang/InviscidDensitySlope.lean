import JabinWang.InviscidSlopeLimit
import JabinWang.InviscidAverageLimit

/-!
# Joint slope control of the density and its first derivatives

A single majorant controls the two terms of a quotient difference.
Averaging the density before taking its logarithm preserves this
inequality because both absolute values are convex.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set

variable {d : ℕ} {p a : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {B C c h₀ : ℝ}

def DensitySlope (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (a : ℝ × Cell d → ℝ) (c C : ℝ) : Prop :=
  ∀ᵐ z ∂cellTimeVolume d, 0 ≤ a z ∧ ∀ y j,
    |g z.1 j z.2 - g z.1 j y| + C / c * |p z - p (z.1,y)| ≤ c * a z * ‖torusPoint (z.2-y)‖

theorem score_difference {u v x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (hv : |v| ≤ C) :
    c * |u / x - v / y| ≤ |u-v| + C / c * |x-y| := by
  have hx' := hc.trans_le hx
  have hy' := hc.trans_le hy
  have hq : |v/y| ≤ C/c := quotient_bound hc hy hv
  have he : x * (u/x - v/y) = u-v - v/y * (x-y) := by
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hx', ← abs_mul, abs_of_pos hx', he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)))

theorem DensitySlope.score (h : DensitySlope p g a c C) (hr : RegularDensity p g c B C)
    (hc : 0 < c) : SlopeControl (quotientGradient p g) a := by
  filter_upwards [h] with z hz
  refine ⟨hz.1, fun y j => (mul_le_mul_iff_right₀ hc).mp ?_⟩
  rw [← mul_assoc]
  exact (score_difference hc (hr.lower z) (hr.lower (z.1,y))
    ((hr.slices z.1).bound j y)).trans (hz.2 y j)

private theorem average_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v p q a : X → ℝ} {b r scale : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ scale)
    (hu : Integrable u μ) (hv : Integrable v μ) (hp : Integrable p μ) (hq : Integrable q μ)
    (ha : Integrable a μ) (h : ∀ᵐ x ∂μ, |u x - v x| + b * |p x - q x| ≤ c * a x * r) :
    |scale * (∫ x, u x ∂μ) - scale * (∫ x, v x ∂μ)| +
      b * |scale * (∫ x, p x ∂μ) - scale * (∫ x, q x ∂μ)| ≤ c * (scale * ∫ x, a x ∂μ) * r := by
  have hi : Integrable (fun x => |u x-v x|) μ := (hu.sub hv).abs
  have hj : Integrable (fun x => b * |p x-q x|) μ := (hp.sub hq).abs.const_mul b
  have he := integral_mono_ae (hi.add'' hj) ((ha.const_mul c).mul_const r) h
  rw [integral_add hi hj, integral_const_mul, integral_mul_const, integral_const_mul] at he
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul scale, abs_of_nonneg hl, ← integral_sub hu hv,
    ← integral_sub hp hq, mul_left_comm b, ← mul_add, mul_left_comm c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hb)).trans he) hl
  · exact abs_integral_le_integral_abs
  · exact abs_integral_le_integral_abs

theorem DensitySlope.average (h : DensitySlope p g a c C) (hr : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : HasLocalExpMoment a) (hh : 0 < h₀) :
    DensitySlope (timeAverage h₀ p) (averageGradient h₀ g) (timeAverage h₀ a) c C := by
  have hm : Measure.QuasiMeasurePreserving
      (fun z : (ℝ × Cell d) × ℝ => (z.1.1 + z.2, z.1.2))
      ((cellTimeVolume d).prod volume) (cellTimeVolume d) := by
    refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun s => ?_)
    have hadd (z : ℝ × Cell d) : z + (s, 0) = (z.1 + s, z.2) := by cases z; simp
    simpa only [hadd] using
      (measurePreserving_add_right (cellTimeVolume d) (s, 0)).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hm.ae h),
    timeAverage_intervalIntegrable ha.1 ha.locallyIntegrable] with z hz hi
  let μ : Measure ℝ := volume.restrict (Ioc 0 h₀)
  have hi' : Integrable (fun s => a (z.1+s,z.2)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp (hi h₀)
  have hg (j x) : Integrable (fun s => g (z.1+s) j x) μ := by
    refine Integrable.of_bound ((hr.measurable j).comp
      (show Measurable (fun s => (z.1+s,x)) by fun_prop)).aestronglyMeasurable C ?_
    exact ae_of_all _ fun s => hr.grad_bound j (z.1+s,x)
  have hp (x) : Integrable (fun s => p (z.1+s,x)) μ :=
    ((hr.continuous.comp (show Continuous (fun s => (z.1+s,x)) by fun_prop)).integrableOn_Icc
      (a := 0) (b := h₀)).mono_set Ioc_subset_Icc_self
  simp only [averageGradient, timeAverage, intervalIntegral.integral_of_le hh.le]
  refine ⟨mul_nonneg (inv_pos.mpr hh).le (integral_nonneg_of_ae
    (ae_restrict_of_ae (hz.mono fun _ hx => hx.1))), ?_⟩
  intro y j
  exact average_bound (div_nonneg hC hc.le) (inv_pos.mpr hh).le (hg j z.2) (hg j y)
    (hp z.2) (hp y) hi' (ae_restrict_of_ae (hz.mono fun _ hx => hx.2 y j))

end JabinWang.Inviscid
