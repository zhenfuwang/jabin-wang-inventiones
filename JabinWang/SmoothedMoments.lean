import JabinWang.PeriodicSmoothing
import JabinWang.TorusMeasure

/-!
# Uniform exponential moments of smoothed tests

The tangent inequality for the exponential bounds the moment of a normalized
average by the average of the moment. On a compact observation region all
the smoothing kernels sample only its closed unit neighborhood. Truncating
there allows us to integrate the convolution on the whole ambient space.
-/

namespace JabinWang

open MeasureTheory Set ContinuousLinearMap
open scoped Pointwise

/-- Jensen's inequality for the exponential of the absolute value under a
normalized weight. Only the weighted functions need to be integrable. -/
theorem exp_abs_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w μ) (h1 : ∫ x, w x ∂μ = 1)
    (hf : Integrable (fun x => w x * f x) μ)
    (hx : Integrable (fun x => w x * Real.exp (c * |f x|)) μ) :
    Real.exp (c * |∫ x, w x * f x ∂μ|) ≤ ∫ x, w x * Real.exp (c * |f x|) ∂μ := by
  let b := c * ∫ x, ‖w x * f x‖ ∂μ
  have hb : c * |∫ x, w x * f x ∂μ| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc
  let L := fun x => c * ‖w x * f x‖ + (1 - b) * w x
  have hL : Integrable L μ := (hf.norm.const_mul c).add (hi.const_mul (1 - b))
  have hL1 : ∫ x, L x ∂μ = 1 := by
    unfold L
    rw [integral_add (hf.norm.const_mul c) (hi.const_mul (1 - b)),
      integral_const_mul, integral_const_mul, h1, mul_one]
    unfold b
    ring
  calc
    _ ≤ Real.exp b := Real.exp_le_exp.mpr hb
    _ = ∫ x, L x * Real.exp b ∂μ := by rw [integral_mul_const, hL1, one_mul]
    _ ≤ _ := by
      refine integral_mono (hL.mul_const _) hx fun x => ?_
      dsimp only [L]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
      calc
        _ = w x * ((c * |f x| - b + 1) * Real.exp b) := by ring
        _ ≤ w x * (Real.exp (c * |f x| - b) * Real.exp b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.add_one_le_exp _) (Real.exp_pos _).le) (hw x)
        _ = _ := by rw [← Real.exp_add, sub_add_cancel]

section Ambient

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [FiniteDimensional ℝ G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {f : G → ℝ} {c : ℝ}

/-- The exponential moment of the smoothed field is pointwise dominated by
the smoothed moment of the field. -/
theorem smoothSeq_exp_le (hc : 0 ≤ c) (hf : LocallyIntegrable f μ)
    (hx : LocallyIntegrable (fun z => Real.exp (c * |f z|)) μ) (n : ℕ) (z : G) :
    Real.exp (c * |smoothSeq μ f n z|) ≤
      smoothSeq μ (fun x => Real.exp (c * |f x|)) n z := by
  let φ := smallBump G n
  have hi (u : G → ℝ) (hu : LocallyIntegrable u μ) :
      Integrable (fun y => φ.normed μ y * u (z - y)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hu z
  exact exp_abs_integral_le (f := fun y => f (z - y)) hc φ.nonneg_normed φ.integrable_normed
    φ.integral_normed (hi _ hf) (hi _ hx)

/-- All kernels in the sequence use only values at distance at most one. -/
theorem smoothSeq_truncate {K : Set G} {z : G} (hz : z ∈ K) (n : ℕ) :
    smoothSeq μ f n z = smoothSeq μ ((K + Metric.closedBall 0 1).indicator f) n z := by
  let φ := smallBump G n
  rw [smoothSeq, smoothSeq, mollify, mollify, convolution_def, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [lsmul_apply, smul_eq_mul]
  by_cases hy : φ.normed μ y = 0
  · change φ.normed μ y * _ = φ.normed μ y * _
    rw [hy, zero_mul, zero_mul]
  have hr : φ.rOut ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hball : y ∈ Metric.ball 0 φ.rOut := φ.support_normed_eq (μ := μ) ▸
    (show y ∈ Function.support (φ.normed μ) from hy)
  have hneg : -y ∈ Metric.closedBall 0 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact (mem_ball_zero_iff.mp hball).le.trans hr
  have hmem : z - y ∈ K + Metric.closedBall 0 1 := by
    rw [sub_eq_add_neg]
    exact Set.add_mem_add hz hneg
  rw [indicator_of_mem hmem]

/-- The integral on an observation region dominated by Haar measure is
bounded by the original moment on the enlarged compact region. -/
theorem smoothSeq_exp_bound_on {K : Set G} {ν : Measure G} (hK : IsCompact K)
    (hν : ν ≤ μ.restrict K) (hc : 0 ≤ c) (hf : LocallyIntegrable f μ)
    (hx : LocallyIntegrable (fun z => Real.exp (c * |f z|)) μ) :
    ∃ C : ℝ, ∀ n, Integrable (fun z => Real.exp (c * |smoothSeq μ f n z|)) ν ∧
      (∫ z, Real.exp (c * |smoothSeq μ f n z|) ∂ν) ≤ C := by
  let K' := K + Metric.closedBall 0 1
  have hK' : IsCompact K' := hK.add (isCompact_closedBall _ _)
  let F := K'.indicator (fun z => Real.exp (c * |f z|))
  have hF : Integrable F μ :=
    (hx.integrableOn_isCompact hK').integrable_indicator hK'.measurableSet
  have hpos (z : G) : 0 ≤ F z := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z
  have hν' : ν ≤ μ := hν.trans Measure.restrict_le_self
  refine ⟨∫ z, F z ∂μ, fun n => ?_⟩
  let φ := smallBump G n
  have hw : Integrable (φ.normed μ) μ := φ.integrable_normed
  have hsum : Integrable (smoothSeq μ F n) μ := hw.integrable_convolution (lsmul ℝ ℝ) hF
  have hbound : ∀ᵐ z ∂ν, Real.exp (c * |smoothSeq μ f n z|) ≤ smoothSeq μ F n z := by
    filter_upwards [ae_mono hν (ae_restrict_mem hK.measurableSet)] with z hz
    exact (smoothSeq_exp_le hc hf hx n z).trans_eq (smoothSeq_truncate hz n)
  have hi : Integrable (fun z => Real.exp (c * |smoothSeq μ f n z|)) ν := by
    refine (hsum.mono_measure hν').mono' ?_ ?_
    · exact (continuous_const.mul (smoothSeq_smooth hf n).continuous.abs).rexp.aestronglyMeasurable
    · simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hbound
  refine ⟨hi, (integral_mono_ae hi (hsum.mono_measure hν') hbound).trans ?_⟩
  have hp : ∀ᵐ z ∂μ, 0 ≤ smoothSeq μ F n z := by
    refine ae_of_all _ fun z => integral_nonneg fun y => ?_
    exact mul_nonneg (φ.nonneg_normed y) (hpos (z - y))
  refine (integral_mono_measure hν' hp hsum).trans_eq ?_
  unfold smoothSeq mollify
  rw [integral_convolution (lsmul ℝ ℝ) hw hF, φ.integral_normed, lsmul_apply, one_smul]

end Ambient

variable {d : ℕ} {f : ℝ × Cell d → ℝ} {c t : ℝ}

private theorem torusTime_le_compact (d : ℕ) (t : ℝ) :
    ∃ K : Set (ℝ × Cell d), IsCompact K ∧
      (volume.restrict (Ioc 0 t)).prod (torusVolume d) ≤ (cellTimeVolume d).restrict K := by
  refine ⟨Icc 0 t ×ˢ univ.pi (fun _ => Icc (0 : ℝ) 1),
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc), ?_⟩
  rw [torusVolume, Measure.prod_restrict]
  exact Measure.restrict_mono
    (prod_mono Ioc_subset_Icc_self (pi_mono fun _ _ => Ico_subset_Icc_self)) le_rfl

/-- In particular, any locally integrable exponential moment is integrable
on the finite time cylinder over the unit cell. -/
theorem integrable_cellTime (hf : LocallyIntegrable f (cellTimeVolume d)) :
    Integrable f ((volume.restrict (Ioc 0 t)).prod (torusVolume d)) := by
  obtain ⟨K, hK, hν⟩ := torusTime_le_compact d t
  exact (hf.integrableOn_isCompact hK).integrable.mono_measure hν

/-- Uniform exponential moments of the mollified test on the time cylinder.
The constant depends only on the original moment on a compact neighborhood. -/
theorem smoothSeq_exp_bound (hc : 0 < c) (_hm : Measurable f)
    (hf : LocallyIntegrable f (cellTimeVolume d))
    (hx : LocallyIntegrable (fun z => Real.exp (c * |f z|)) (cellTimeVolume d)) :
    let ν := (volume.restrict (Ioc 0 t)).prod (torusVolume d)
    ∃ C : ℝ, ∀ n,
      Integrable (fun z => Real.exp (c * |smoothSeq (cellTimeVolume d) f n z|)) ν ∧
      (∫ z, Real.exp (c * |smoothSeq (cellTimeVolume d) f n z|) ∂ν) ≤ C := by
  obtain ⟨K, hK, hν⟩ := torusTime_le_compact d t
  exact smoothSeq_exp_bound_on hK hν hc.le hf hx

end JabinWang
