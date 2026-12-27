import JabinWang.InviscidSlopeLimit

/-!
# Smoothing a spatial slope bound

The same bump translates both points, preserving their separation.
A one-sided slope bound on the cover therefore convolves against
the same normalized kernel as the gradient.
-/

namespace JabinWang.Inviscid
open MeasureTheory ContinuousLinearMap

variable {d : ℕ} {C : ℝ} {g : ℝ → Fin d → Cell d → ℝ} {p a b : ℝ × Cell d → ℝ}

theorem SlopeControl.smooth (h : SlopeControl g a) (hi : LocallyIntegrable a (cellTimeVolume d))
    (hp : LipschitzTest p b g C) (n : ℕ) :
    SlopeControl (testGradient (mollifiedTest p n)) (smoothSeq (cellTimeVolume d) a n) := by
  let μ := cellTimeVolume d
  letI : Measure.IsNegInvariant μ := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ
  let φ := smallBump (ℝ × Cell d) n
  let G (j : Fin d) := fun z : ℝ × Cell d => g z.1 j z.2
  have hg (j) (z : ℝ × Cell d) : Integrable (fun y => φ.normed μ y * G j (z-y)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
      (bounded_local (hp.measurable j) (C := C) fun w => hp.bound j w.1 w.2) z
  filter_upwards with z
  have ha : Integrable (fun y => φ.normed μ y * a (z-y)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hi z
  have hs := (Measure.measurePreserving_sub_left μ z).quasiMeasurePreserving.ae h
  constructor
  · change 0 ≤ ∫ y, φ.normed μ y * a (z-y) ∂μ
    exact integral_nonneg_of_ae (hs.mono fun y hy => mul_nonneg (φ.nonneg_normed _) hy.1)
  intro x j
  rw [hp.grad_eq n j z, hp.grad_eq n j (z.1,x)]
  let r := ‖torusPoint (z.2 - x)‖
  change |(∫ y, φ.normed μ y * G j (z-y) ∂μ) -
    ∫ y, φ.normed μ y * G j ((z.1,x)-y) ∂μ| ≤ (∫ y, φ.normed μ y * a (z-y) ∂μ) * r
  rw [← integral_sub (hg j z) (hg j (z.1,x)), ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (ha.mul_const r) ?_
  filter_upwards [hs] with y hy
  dsimp only [G, Prod.fst_sub, Prod.snd_sub]
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right, r] using hy.2 (x-y.2) j

end JabinWang.Inviscid
