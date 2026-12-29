import JabinWang.JFA.Translation

/-!
# Translation control after localization

A smooth cutoff can have unbounded support in some directions. Only
the mass and the weak directional derivative on its support enter the
estimate. The proof works for a single displacement at a time.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m : Measure E} {s : Set E} {χ f g : E → ℝ} {u : E}
  {A B : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem integrable_cut (hi : IntegrableOn f s m) (hχ : Measurable χ)
    (hs : ∀ x ∉ s, χ x = 0) (hb : ∀ x, ‖χ x‖ ≤ B) :
    Integrable (fun x => f x * χ x) m := by
  have hs' : Function.support (fun x => f x * χ x) ⊆ s := by
    intro x hx
    exact by_contra fun hn => hx (by simp [hs x hn])
  apply (integrableOn_iff_integrable_of_support_subset hs').mp
  simpa only [mul_comm] using Integrable.bdd_mul hi hχ.aestronglyMeasurable ⟨B,hb⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem integral_cut (hs : MeasurableSet s) (hi : IntegrableOn f s m) (hχ : Measurable χ)
    (hz : ∀ x ∉ s, χ x = 0) (hb : ∀ x, ‖χ x‖ ≤ B) :
    (∫ x, ‖f x * χ x‖ ∂m) ≤ (∫ x in s, ‖f x‖ ∂m) * B := by
  rw [← integral_indicator hs,← integral_mul_const]
  refine integral_mono (integrable_cut hi hχ hz hb).norm
    ((integrable_indicator_iff hs).mpr (Integrable.norm hi) |>.mul_const _) fun x => ?_
  by_cases h : x ∈ s
  · rw [indicator_of_mem h,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · simp [h,hz x h]

theorem cut_variation (hs : MeasurableSet s) (hf : IntegrableOn f s m) (hg : IntegrableOn g s m)
    (hw : WeakPartial m f g u) (hd : ContDiff ℝ ∞ χ)
    (hz : ∀ x ∉ s, χ x = 0 ∧ fderiv ℝ χ x u = 0)
    (ha : ∀ x, ‖χ x‖ ≤ A) (hb : ∀ x, ‖fderiv ℝ χ x u‖ ≤ B) :
    TestVariation m (fun x => f x * χ x) u
      ((∫ x in s, ‖g x‖ ∂m) * A + (∫ x in s, ‖f x‖ ∂m) * B) := by
  let k := fun x => fderiv ℝ χ x u
  have hχ := hd.continuous.measurable
  have hk : Measurable k :=
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have hz1 := fun x h => (hz x h).1
  have hz2 := fun x h => (hz x h).2
  have h1 := integrable_cut hg hχ hz1 ha
  have h2 := integrable_cut hf hk hz2 hb
  have h3 := integrable_cut hf hχ hz1 ha
  have hp : WeakPartial m (fun x => f x * χ x) (fun x => g x * χ x + f x * k x) u := by
    intro ψ hψ hsup
    have hi : Integrable (fun x => f x * χ x * fderiv ℝ ψ x u) m :=
      h3.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hsup.fderiv_apply ℝ _)
    have hj : Integrable (fun x => f x * k x * ψ x) m :=
      h2.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hψ.continuous hsup
    have hl : Integrable (fun x => g x * χ x * ψ x) m :=
      h1.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hψ.continuous hsup
    have he (x : E) : f x * fderiv ℝ (χ*ψ) x u =
        f x * χ x * fderiv ℝ ψ x u + f x * k x * ψ x := by
      rw [((hd.differentiable (by simp) x).hasFDerivAt.mul
        (hψ.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp only [k,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    have hw' := hw (χ * ψ) (hd.mul hψ) hsup.mul_left
    simp only [he,Pi.mul_apply,← mul_assoc] at hw'
    rw [integral_add hi hj] at hw'
    simp only [add_mul]
    rw [integral_add hl hj]
    linarith
  refine (variation_of_weakPartial h3 (h1.add h2) hp).mono ?_
  refine (integral_mono (h1.add h2).norm (h1.norm.add h2.norm)
    (fun x => norm_add_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h1.norm h2.norm]
  exact add_le_add (integral_cut hs hg hχ hz1 ha) (integral_cut hs hf hk hz2 hb)

end
end JabinWang.JFA
