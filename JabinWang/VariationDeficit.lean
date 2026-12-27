import JabinWang.MarginalError

/-!
# One-sided moment bounds on the L¹ distance to a reference probability
-/

namespace JabinWang

open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p f : X → ℝ} {V : ℝ}

private theorem deficit_scalar {a p f : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) (ha : 0 ≤ a) :
    2*a*(f-p*f) ≤ |p-1| + a^2 * f^2 := by
  rcases le_total p 1 with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith only [sq_nonneg (1-p-a*f), mul_nonneg hp (sub_nonneg.mpr he)]
  · have hx : f - p*f ≤ 0 := sub_nonpos.mpr (le_mul_of_one_le_left hf he)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans (by positivity)

/-- Only the reference second moment enters. This is useful when the
observable has a finite bound that grows with the particle count. -/
theorem variation_deficit_sq (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hm : ∫ x, p x ∂μ = 1)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => p x * f x) μ)
    (hv : 0 < V) (hV : ∫ x, f x ^ 2 ∂μ ≤ V)
    (hd : (∫ x, p x * f x ∂μ) ≤ ∫ x, f x ∂μ) :
    ENNReal.ofReal (((∫ x, f x ∂μ) - ∫ x, p x * f x ∂μ)^2 / V) ≤
      eLpNorm (p - fun _ => 1) 1 μ := by
  let D := (∫ x, f x ∂μ) - ∫ x, p x * f x ∂μ
  have ha : 0 ≤ D/V := div_nonneg (sub_nonneg.mpr hd) hv.le
  have hpi : Integrable (p - fun _ => 1) μ :=
    (integrable_of_integral_eq_one hm).sub (integrable_const _)
  have ht : 2 * (D/V) * D ≤
      (∫ x, ‖((p - fun _ => 1 : X → ℝ) x)‖ ∂μ) + (D/V)^2 * ∫ x, f x^2 ∂μ := by
    unfold D
    rw [← integral_sub hi hg, ← integral_const_mul, ← integral_const_mul _ (fun x => f x ^ 2),
      ← integral_add hpi.norm (hj.const_mul _)]
    refine integral_mono_ae ((hi.sub hg).const_mul _) (hpi.norm.add (hj.const_mul _)) ?_
    filter_upwards [hp,hf] with x hx hy
    unfold D at ha
    rw [← integral_sub hi hg] at ha
    exact deficit_scalar hx hy ha
  have hu := ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (sq_nonneg _)))
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hpi]
  apply ENNReal.ofReal_le_ofReal
  change D^2/V ≤ _
  field_simp at hu ⊢
  linarith only [hu]

end JabinWang
