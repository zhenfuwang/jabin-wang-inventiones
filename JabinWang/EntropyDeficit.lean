import JabinWang.WeakEntropy

/-!
# One-sided control of a nonnegative observable by relative entropy
-/

namespace JabinWang

open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p f : X → ℝ} {a B : ℝ}

private theorem exp_neg_quadratic {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) ≤ 1 - t + t^2 := by
  rw [exp_neg]
  have he : (exp t)⁻¹ ≤ (t + 1)⁻¹ :=
    by simpa only [one_div] using
      one_div_le_one_div_of_le (by positivity : 0 < t+1) (add_one_le_exp t)
  refine he.trans ?_
  rw [← one_div, div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ t^3 by positivity]

/-- A lower deviation can be estimated using just the second moment
under the reference measure. The perturbed law can have zeros. -/
theorem entropy_deficit [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hm : ∫ x, p x ∂μ = 1)
    (he : Integrable (fun x => p x * log (p x)) μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => p x * f x) μ)
    (ha : 0 ≤ a) :
    a * ((∫ x, f x ∂μ) - ∫ x, p x * f x ∂μ) ≤
      logPairing μ p p + a^2 * (∫ x, f x ^ 2 ∂μ) := by
  have hpi := integrable_of_integral_eq_one hm
  have hu : (∫ x, a * (f x - p x * f x) ∂μ) ≤
      ∫ x, (p x * log (p x) - p x + 1) + a^2 * f x ^ 2 ∂μ := by
    apply integral_mono_ae ((hi.sub hg).const_mul _)
      (((he.sub hpi).add (integrable_const 1)).add (hj.const_mul _))
    filter_upwards [hp,hf] with x hx hy
    have hb := mul_le_entropy_exp hx (-(a * f x)) zero_lt_one
    rw [log_one, div_one] at hb
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [hb, exp_neg_quadratic (mul_nonneg ha hy)]
  have hk : Integrable (fun x => p x * log (p x) - p x) μ := he.sub hpi
  have hl : Integrable (fun x => p x * log (p x) - p x + 1) μ := hk.add (integrable_const _)
  rw [integral_const_mul, integral_sub hi hg,
    integral_add hl (hj.const_mul _),
    integral_add hk (integrable_const 1),
    integral_sub he hpi, hm, integral_const, integral_const_mul] at hu
  simpa [logPairing] using hu

/-- The square of the deficit is bounded by four times the reference
second moment times the unnormalized entropy. -/
theorem entropy_deficit_sq [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hm : ∫ x, p x ∂μ = 1)
    (he : Integrable (fun x => p x * log (p x)) μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => p x * f x) μ)
    (hb : 0 < B) (hB : ∫ x, f x ^ 2 ∂μ ≤ B)
    (hd : (∫ x, p x * f x ∂μ) ≤ ∫ x, f x ∂μ) :
    ((∫ x, f x ∂μ) - ∫ x, p x * f x ∂μ)^2 ≤ 4 * B * logPairing μ p p := by
  let D := (∫ x, f x ∂μ) - ∫ x, p x * f x ∂μ
  have h := entropy_deficit hp hm he hf hi hj hg
    (div_nonneg (show 0 ≤ D from sub_nonneg.mpr hd) (by positivity : 0 ≤ 2 * B))
  have ht := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (sq_nonneg _)))
  change D / (2 * B) * D ≤ _ at ht
  change D^2 ≤ _
  field_simp at ht
  linarith only [ht]

end JabinWang
