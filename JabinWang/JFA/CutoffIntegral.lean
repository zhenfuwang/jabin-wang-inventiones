import JabinWang.JFA.KineticLaw

/-!
# A common cutoff for transport and velocity integration by parts

The separate second derivative terms need not be integrable at infinity.
Keep the same radial cutoff until they have cancelled, then use dominated
convergence for the combined integrand.
-/

namespace JabinWang.JFA
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {f g : E → ℝ} {a b : ℝ}

/-- An integral defined by a common smooth exhaustion. -/
structure CutoffIntegral (R : E → E) (μ : Measure E) (f : E → ℝ) (a : ℝ) : Prop where
  integrable : ∀ n, Integrable (fun w => radial n (R w) * f w) μ
  limit : Tendsto (fun n => ∫ w, radial n (R w) * f w ∂μ) atTop (𝓝 a)

namespace CutoffIntegral

variable {R : E → E}

omit [BorelSpace E] in
theorem sub (h : CutoffIntegral R μ f a) (h' : CutoffIntegral R μ g b) :
    CutoffIntegral R μ (fun w => f w - g w) (a - b) := by
  constructor
  · intro n
    simp_rw [mul_sub]
    exact (h.integrable n).sub (h'.integrable n)
  · simp_rw [mul_sub,fun n => integral_sub (h.integrable n) (h'.integrable n)]
    exact h.limit.sub h'.limit

omit [BorelSpace E] in
theorem scale (h : CutoffIntegral R μ f a) (c : ℝ) :
    CutoffIntegral R μ (fun w => c * f w) (c * a) := by
  constructor
  · intro n
    simp_rw [mul_left_comm _ c]
    exact (h.integrable n).const_mul c
  · simp_rw [mul_left_comm _ c,integral_const_mul]
    exact h.limit.const_mul c

omit [BorelSpace E] in
theorem sum {ι : Type*} [Fintype ι] {F : ι → E → ℝ} {v : ι → ℝ}
    (h : ∀ i, CutoffIntegral R μ (F i) (v i)) :
    CutoffIntegral R μ (fun w => ∑ i, F i w) (∑ i, v i) := by
  constructor
  · intro n
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum _ (fun i _ => (h i).integrable n)
  · refine (tendsto_finset_sum _ (fun i _ => (h i).limit)).congr' ?_
    exact Eventually.of_forall fun n => by
      simp_rw [Finset.mul_sum,integral_finset_sum _ (fun i _ => (h i).integrable n)]

omit [BorelSpace E] in
theorem zero (R : E → E) (μ : Measure E) : CutoffIntegral R μ (fun _ => 0) 0 := by
  constructor <;> simp

omit [BorelSpace E] in
theorem eq (h : CutoffIntegral R μ f a) (hi : Integrable f μ) : a = ∫ w, f w ∂μ := by
  refine tendsto_nhds_unique h.limit
    (tendsto_integral_of_dominated_convergence (fun w => ‖f w‖)
      (fun n => (h.integrable n).aestronglyMeasurable) hi.norm
      (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_))
  · rw [norm_mul, Real.norm_of_nonneg (radial_mem n (R w)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (radial_mem n (R w)).2
  · simpa using (radial_limit (R w)).mul_const (f w)

end CutoffIntegral

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [SigmaFinite m]
  {p : ℝ → Y → ℝ} {T t r : ℝ} {A : ℝ × Y → ℝ × Y} {c φ : ℝ × Y → ℝ}

omit [BorelSpace Y] [MeasurableSpace Y] in
theorem weakOp_cutoff (D : Boundary Y) (A : ℝ × Y → ℝ × Y) (c : ℝ × Y → ℝ)
    (h : ContDiff ℝ ∞ φ) (n : ℕ) (w : ℝ × Y) :
    weakOp A c (D.cutoff n * φ) w =
      D.cutoff n w * weakOp A c φ w + fderiv ℝ (D.cutoff n) w (A w) * φ w := by
  have he := (((D.cutoff_smooth n).differentiable (by simp) w).hasFDerivAt.mul
    (h.differentiable (by simp) w).hasFDerivAt).fderiv
  unfold weakOp
  rw [he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Pi.mul_apply,smul_eq_mul]
  ring

omit [SigmaFinite m] in
theorem pairing_cutoff (D : Boundary Y) {C : ℝ} (hp : Density m (p t)) (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ y, ‖φ (t,y)‖ ≤ C) :
    Tendsto (fun n => pairing m p (D.cutoff n * φ) t) atTop (𝓝 (pairing m p φ t)) := by
  haveI : IsProbabilityMeasure (laws m p t) := hp.probability
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (((D.cutoff_smooth n).continuous.mul hφ.continuous).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (D.cutoff_mem n (t,y)).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.cutoff_mem n (t,y)).2).trans (hb y)
  · simpa using (D.cutoff_limit (t,y)).mul_const (φ (t,y))

theorem WeakRule.exhaust {B : Boundary Y} (h : WeakRule m p T A c r B)
    (D : Boundary Y) (hD : ∀ n, B.Glued (D.cutoff n)) (hG : B.Glued φ)
    (hp : DensityPath m p T) (ht : t ∈ Icc 0 T) (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ y, ‖φ (s,y)‖ ≤ C)
    (hm : Measurable A) :
    CutoffIntegral D.fold (flow m p t) (weakOp A c φ)
      (r * (pairing m p φ t - pairing m p φ 0)) := by
  let err (n : ℕ) (w : ℝ × Y) := fderiv ℝ (D.cutoff n) w (A w) * φ w
  obtain ⟨B,hB,hv⟩ := D.cutoff_bound
  have hg := h.growth.mono_measure (flow_mono m p ht.2)
  have hh n := h.selected _ ((D.cutoff_smooth n).mul hφ) (D.cutoff_compact n).mul_right ((hD n).mul hG) t ht
  have hm' (n : ℕ) : AEStronglyMeasurable (err n) (flow m p t) := by
    have hc : Continuous (fun u : ((ℝ × Y) →L[ℝ] ℝ) × (ℝ × Y) => u.1 u.2) :=
      continuous_fst.clm_apply continuous_snd
    have hd := (D.cutoff_smooth n).continuous_fderiv (by simp)
    exact ((hc.measurable.comp (hd.measurable.prodMk hm)).mul
      hφ.continuous.measurable).aestronglyMeasurable
  have hev n : ∀ᵐ w ∂flow m p t, ‖err n w‖ ≤ B * (‖A w‖ / (1 + ‖w‖)) * C := by
    filter_upwards [flow_time m p t] with w hw
    unfold err
    rw [norm_mul]
    exact mul_le_mul (hv n w (A w)) (hb w.1 ⟨hw.1,hw.2.trans ht.2⟩ w.2)
      (norm_nonneg _) (by positivity)
  have hi n := ((hg.const_mul B).mul_const C).mono' (hm' n) (hev n)
  have he n w : radial n (D.fold w) * weakOp A c φ w = weakOp A c (D.cutoff n * φ) w - err n w := by
    rw [weakOp_cutoff D A c hφ]
    exact (add_sub_cancel_right _ _).symm
  have herr : Tendsto (fun n => ∫ w, err n w ∂flow m p t) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ × Y, (0 : ℝ) ∂flow m p t from (integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence _ hm' ((hg.const_mul B).mul_const C)
      hev (ae_of_all _ fun w => ?_)
    simpa [err] using (D.cutoff_deriv_limit w (A w)).mul_const (φ w)
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hleft := ((pairing_cutoff D (hp.density t ht) hφ (hb t ht)).sub
    (pairing_cutoff D (hp.density 0 h0) hφ (hb 0 h0))).const_mul r
  constructor
  · intro n
    simp_rw [he]
    exact (hh n).1.sub (hi n)
  · have hlim := (hleft.congr' (Eventually.of_forall fun n => (hh n).2)).sub herr
    rw [sub_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    simp_rw [he]
    exact (integral_sub (hh n).1 (hi n)).symm

end
end JabinWang.JFA
