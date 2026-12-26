import JabinWang.SmoothedMoments
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithms and quotients of fields with weak partial derivatives

Smoothing the fields gives classical identities on the Euclidean cover.
On the support of a test the relevant majorants can also be smoothed.
After truncation to a compact neighborhood they retain their full integral.
This proves the limit identities with only local integrability of the
unbounded derivatives.
-/

namespace JabinWang
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Pointwise

section Convergence
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F V : ℕ → Ω → ℝ} {f v : Ω → ℝ}

/-- For a nonnegative sequence, clipping by its limit gives a convergent
lower bound on its integrals. -/
private theorem integral_lower_approx (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hp : ∀ n x, 0 ≤ F n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (∫ x, f x ∂μ)) ∧ ∀ n, a n ≤ ∫ x, F n x ∂μ := by
  have hi (n) : Integrable (fun x => min (F n x) (f x)) μ := (hF n).inf hf
  refine ⟨fun n => ∫ x, min (F n x) (f x) ∂μ, ?_,
    fun n => integral_mono (hi n) (hF n) fun _ => min_le_left _ _⟩
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => (hi n).aestronglyMeasurable) hf.abs (fun n => ae_of_all _ fun x => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (hp n x))
      (neg_abs_le _), (min_le_right _ _).trans (le_abs_self _)⟩
  · filter_upwards [hl] with x hx
    simpa using hx.min (tendsto_const_nhds (x := f x))

/-- A majorant may depend on the scale if it converges almost everywhere
and its integrals converge to the integral of its limit. -/
private theorem integral_moving_bound
    (hF : ∀ n, Integrable (F n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hV : ∀ n, Integrable (V n) μ) (hv : Integrable v μ)
    (hvl : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (v x)))
    (hI : Tendsto (fun n => ∫ x, V n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)))
    (hb : ∀ n x, ‖F n x‖ ≤ V n x) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hf : Integrable f μ := by
    refine hv.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun n =>
      (hF n).aestronglyMeasurable) hl) ?_
    filter_upwards [hl, hvl] with x hx hy
    exact le_of_tendsto_of_tendsto' hx.norm hy (fun n => hb n x)
  obtain ⟨a, ha, ha'⟩ := integral_lower_approx (F := fun n => V n + F n)
    (fun n => (hV n).add (hF n)) (hv.add hf) (fun n x => by
      exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hb n x))) (by
        filter_upwards [hl, hvl] with x hx hy
        exact hy.add hx)
  obtain ⟨b, hb, hb'⟩ := integral_lower_approx (F := fun n => V n - F n)
    (fun n => (hV n).sub (hF n)) (hv.sub hf) (fun n x =>
      sub_nonneg.mpr ((le_abs_self _).trans (hb n x))) (by
        filter_upwards [hl, hvl] with x hx hy
        exact hy.sub hx)
  rw [integral_add' hv hf] at ha
  rw [integral_sub' hv hf] at hb
  have hlow := ha.sub hI
  have hupp := hI.sub hb
  rw [add_sub_cancel_left] at hlow
  rw [sub_sub_cancel] at hupp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
  · intro n
    have h := ha' n
    rw [integral_add' (hV n) (hF n)] at h
    exact sub_le_iff_le_add'.mpr h
  · intro n
    have h := hb' n
    rw [integral_sub' (hV n) (hF n)] at h
    exact le_sub_comm.mp h

end Convergence

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [BorelSpace G] [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {f g h k : G → ℝ} {v : G} {c C B : ℝ}

private theorem smoothSeq_mono (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (hfg : ∀ x, f x ≤ g x) (n : ℕ) (x : G) : smoothSeq μ f n x ≤ smoothSeq μ g n x := by
  let φ := smallBump G n
  have hi (u : G → ℝ) (hu : LocallyIntegrable u μ) :
      Integrable (fun y => φ.normed μ y * u (x - y)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hu x
  exact integral_mono (hi _ hf) (hi _ hg) fun y =>
    mul_le_mul_of_nonneg_left (hfg _) (φ.nonneg_normed _)

private theorem smoothSeq_const (μ : Measure G) [μ.IsAddHaarMeasure] (a : ℝ) (n : ℕ) (x : G) :
    smoothSeq μ (fun _ => a) n x = a := by
  rw [smoothSeq, mollify, convolution_def]
  simp only [lsmul_apply, smul_eq_mul, integral_mul_const, ContDiffBump.integral_normed, one_mul]

/-- A lower bound passes through a normalized nonnegative smoothing kernel. -/
theorem le_smoothSeq (hf : LocallyIntegrable f μ) (hl : ∀ x, c ≤ f x) (n : ℕ) (x : G) :
    c ≤ smoothSeq μ f n x :=
  (smoothSeq_const μ c n x).symm.le.trans
    (smoothSeq_mono continuous_const.locallyIntegrable hf hl n x)

private theorem abs_smoothSeq_le (hg : LocallyIntegrable g μ) (hfg : ∀ x, |f x| ≤ g x)
    (n : ℕ) (x : G) : |smoothSeq μ f n x| ≤ smoothSeq μ g n x := by
  let φ := smallBump G n
  have hi : Integrable (fun y => φ.normed μ y * g (x - y)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hg x
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun y => ?_)
  change ‖φ.normed μ y * f (x - y)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
  exact mul_le_mul_of_nonneg_left (hfg _) (φ.nonneg_normed _)

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
private theorem locallyIntegrable_abs (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun x => |f x|) μ := by
  rw [← locallyIntegrableOn_univ]
  simpa only [Real.norm_eq_abs] using (hf.locallyIntegrableOn univ).norm

/-- The majorant is a constant times the smoothing of a fixed nonnegative
locally integrable function. -/
private def SmoothedBound (μ : Measure G) (F : ℕ → G → ℝ) : Prop :=
  ∃ W : G → ℝ, LocallyIntegrable W μ ∧ (∀ x, 0 ≤ W x) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n x, |F n x| ≤ smoothSeq μ W n x * A

private theorem SmoothedBound.pairing {F : ℕ → G → ℝ} {ψ : G → ℝ}
    (hb : SmoothedBound μ F) (hF : ∀ n, Continuous (F n))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, F n x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  obtain ⟨W, hW, hw, A, hA, hbound⟩ := hb
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hψ
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let K := tsupport ψ + Metric.closedBall 0 1
  have hK : IsCompact K := IsCompact.add hs (isCompact_closedBall _ _)
  let U := K.indicator W
  have hi : Integrable U μ :=
    (hW.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  have hi' (n) : Integrable (smoothSeq μ U n) μ :=
    (smallBump G n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hi
  refine integral_moving_bound (V := fun n x => smoothSeq μ U n x * (A * M))
    (v := fun x => U x * (A * M)) (fun n =>
      ((hF n).mul hψ).integrable_of_hasCompactSupport hs.mul_left) ?_
    (fun n => (hi' n).mul_const _) (hi.mul_const _) ?_ ?_ ?_
  · filter_upwards [hl] with x hx
    exact hx.mul_const _
  · filter_upwards [smoothSeq_ae hi.locallyIntegrable] with x hx
    exact hx.mul_const _
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [smoothSeq, mollify]
    rw [integral_mul_const, integral_mul_const, integral_convolution (lsmul ℝ ℝ)
      (smallBump G n).integrable_normed hi, ContDiffBump.integral_normed, lsmul_apply, one_smul]
  · intro n x
    dsimp only
    by_cases hx : ψ x = 0
    · rw [hx, mul_zero, norm_zero]
      exact mul_nonneg (le_smoothSeq hi.locallyIntegrable
        (indicator_nonneg fun z _ => hw z) n x) (mul_nonneg hA hM')
    rw [norm_mul, Real.norm_eq_abs, ← mul_assoc]
    have he : smoothSeq μ W n x = smoothSeq μ U n x := smoothSeq_truncate
      (subset_tsupport ψ (Function.mem_support.mpr hx)) n
    rw [← he]
    exact mul_le_mul (hbound _ _) (hM x) (norm_nonneg _)
      ((abs_nonneg _).trans (hbound _ _))

private theorem weakPartial_of_smooth_limit {F H : ℕ → G → ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (he : ∀ n x, fderiv ℝ (F n) x v = H n x)
    (hfb : SmoothedBound μ F) (hgb : SmoothedBound μ H)
    (hfl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hgl : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (g x))) :
    WeakPartial μ f g v := by
  intro ψ hψ hs
  have hd (n) : Continuous (fun x => fderiv ℝ (F n) x v) :=
    ((hF n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hH (n) : Continuous (H n) := by
    simpa only [he] using hd n
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine tendsto_nhds_unique_of_eventuallyEq
    (hfb.pairing (fun n => (hF n).continuous) hfl hdψ (hs.fderiv_apply ℝ v))
    (hgb.pairing hH hgl hψ.continuous hs).neg (Eventually.of_forall fun n => ?_)
  dsimp only
  simp_rw [← he]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hd n).mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (((hF n).continuous.mul hdψ).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v).mul_left)
    (((hF n).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hF n).differentiable (by simp)) (hψ.differentiable (by simp))

private theorem div_abs_bound {x y z : ℝ} (hc : 0 < c) (hy : c ≤ y) (hx : |x| ≤ z) :
    |x / y| ≤ z * c⁻¹ := by
  rw [abs_div, abs_of_pos (hc.trans_le hy), div_eq_mul_inv]
  exact mul_le_mul hx (inv_anti₀ hc hy)
    (inv_pos.mpr (hc.trans_le hy)).le ((abs_nonneg _).trans hx)

private theorem smoothedBound_div (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (hc : 0 < c) (hl : ∀ x, c ≤ f x) :
    SmoothedBound μ (fun n x => smoothSeq μ g n x / smoothSeq μ f n x) := by
  have hw := locallyIntegrable_abs hg
  exact ⟨_, hw, fun _ => abs_nonneg _, c⁻¹, (inv_pos.mpr hc).le, fun n x =>
    div_abs_bound hc (le_smoothSeq hf hl n x) (abs_smoothSeq_le hw (fun _ => le_rfl) n x)⟩

/-- A uniformly positive bounded field with a locally integrable weak
derivative satisfies the logarithmic chain rule on the ambient space. -/
theorem WeakPartial.log (h : WeakPartial μ f g v) (hf : Continuous f)
    (hg : LocallyIntegrable g μ) (hc : 0 < c) (hl : ∀ z, c ≤ f z) (hu : ∀ z, f z ≤ C) :
    WeakPartial μ (fun z => Real.log (f z)) (fun z => g z / f z) v := by
  have hi : LocallyIntegrable f μ := hf.locallyIntegrable
  have hp (n x) := hc.trans_le (le_smoothSeq hi hl n x)
  have hu' (n x) : JabinWang.smoothSeq μ f n x ≤ C :=
    (smoothSeq_mono hi continuous_const.locallyIntegrable hu n x).trans_eq
      (smoothSeq_const μ C n x)
  refine weakPartial_of_smooth_limit
    (F := fun n x => Real.log (JabinWang.smoothSeq μ f n x))
    (H := fun n x => JabinWang.smoothSeq μ g n x / JabinWang.smoothSeq μ f n x)
    (fun n => (smoothSeq_smooth hi n).log (fun x => (hp n x).ne')) ?_ ?_
    (smoothedBound_div hi hg hc hl) ?_ ?_
  · intro n x
    dsimp only
    rw [fderiv.log ((smoothSeq_smooth hi n).differentiable (by simp) x) (hp n x).ne',
      smul_apply, smul_eq_mul, h.smoothSeq hi, div_eq_mul_inv, mul_comm]
  · let M := |Real.log c| + |Real.log C|
    refine ⟨fun _ => M, continuous_const.locallyIntegrable, fun _ =>
      add_nonneg (abs_nonneg _) (abs_nonneg _), 1, zero_le_one, fun n x => ?_⟩
    rw [smoothSeq_const, mul_one]
    unfold M
    apply abs_le.mpr
    constructor
    · linarith only [Real.log_le_log hc (le_smoothSeq hi hl n x),
        neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith only [Real.log_le_log (hp n x) (hu' n x),
        le_abs_self (Real.log C), abs_nonneg (Real.log c)]
  · filter_upwards [smoothSeq_ae hi] with x hx
    exact hx.log (hc.trans_le (hl x)).ne'
  · filter_upwards [smoothSeq_ae hi, smoothSeq_ae hg] with x hx hy
    exact hy.div hx (hc.trans_le (hl x)).ne'

/-- Quotient rule for a weakly differentiable numerator. Only the derivative
of the denominator needs to be bounded. The numerator and its derivative
may both be merely locally integrable. -/
theorem WeakPartial.div (hh : WeakPartial μ h k v) (hfg : WeakPartial μ f g v)
    (hf : Continuous f) (hg : LocallyIntegrable g μ) (hh' : LocallyIntegrable h μ)
    (hk : LocallyIntegrable k μ) (hc : 0 < c) (hl : ∀ z, c ≤ f z) (hb : ∀ z, ‖g z‖ ≤ B) :
    WeakPartial μ (fun z => h z / f z)
      (fun z => k z / f z - (g z / f z) * (h z / f z)) v := by
  have hi : LocallyIntegrable f μ := hf.locallyIntegrable
  have hp (n x) := hc.trans_le (le_smoothSeq hi hl n x)
  let Q := fun n x => JabinWang.smoothSeq μ h n x / JabinWang.smoothSeq μ f n x
  have hQ (n) : ContDiff ℝ ∞ (Q n) :=
    (smoothSeq_smooth hh' n).div (smoothSeq_smooth hi n) (fun x => (hp n x).ne')
  refine weakPartial_of_smooth_limit (F := Q)
    (H := fun n x => JabinWang.smoothSeq μ k n x / JabinWang.smoothSeq μ f n x -
      (JabinWang.smoothSeq μ g n x / JabinWang.smoothSeq μ f n x) * Q n x)
    hQ ?_ (smoothedBound_div hi hh' hc hl) ?_ ?_ ?_
  · intro n x
    have he : (fun z => Q n z * JabinWang.smoothSeq μ f n z) = JabinWang.smoothSeq μ h n := by
      funext z
      exact div_mul_cancel₀ _ (hp n z).ne'
    have hd := congrArg (fun l : G →L[ℝ] ℝ => l v)
      (fderiv_fun_mul ((hQ n).differentiable (by simp) x)
        ((smoothSeq_smooth hi n).differentiable (by simp) x))
    rw [he] at hd
    simp only [add_apply, smul_apply, smul_eq_mul, hfg.smoothSeq hi, hh.smoothSeq hh'] at hd
    dsimp only
    rw [hd]
    field_simp [(hp n x).ne']
    ring
  · let W := fun x => |k x| + |h x|
    have hW : LocallyIntegrable W μ := (locallyIntegrable_abs hk).add (locallyIntegrable_abs hh')
    have hB := (norm_nonneg _).trans (hb 0)
    refine ⟨W, hW, fun x => add_nonneg (abs_nonneg _) (abs_nonneg _),
      c⁻¹ + (B * c⁻¹) * c⁻¹, by positivity, fun n x => ?_⟩
    have hd := le_smoothSeq hi hl n x
    have hk' := div_abs_bound hc hd (abs_smoothSeq_le (f := k) hW
      (fun y => le_add_of_nonneg_right (abs_nonneg _)) n x)
    have hh'' := div_abs_bound hc hd (abs_smoothSeq_le (f := h) hW
      (fun y => le_add_of_nonneg_left (abs_nonneg _)) n x)
    have hg' : |JabinWang.smoothSeq μ g n x / JabinWang.smoothSeq μ f n x| ≤ B * c⁻¹ :=
      div_abs_bound hc hd (smoothSeq_bound hb n x)
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hk' (mul_le_mul hg' hh'' (abs_nonneg _) (by positivity))).trans_eq
      (by ring)
  · filter_upwards [smoothSeq_ae hi, smoothSeq_ae hh'] with x hx hy
    exact hy.div hx (hc.trans_le (hl x)).ne'
  · filter_upwards [smoothSeq_ae hi, smoothSeq_ae hh', smoothSeq_ae hk, smoothSeq_ae hg]
      with x hx hy hz hw
    have h0 := (hc.trans_le (hl x)).ne'
    exact (hz.div hx h0).sub ((hw.div hx h0).mul (hy.div hx h0))

end JabinWang
