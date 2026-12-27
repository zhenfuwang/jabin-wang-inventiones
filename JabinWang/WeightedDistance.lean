import JabinWang.TensorStatistic

/-!
# Distances between scaled densities of mass one
-/

namespace JabinWang

open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q g φ : X → ℝ} {a b c : ℝ} {k : ℕ}


/-- The total mass discrepancy and half the rescaled distance are
both bounded by the weighted L¹ distance. -/
theorem weighted_l1_lower (hpm : ∫ x, p x ∂μ = 1) (hqm : ∫ x, q x ∂μ = 1)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (ha : 0 ≤ a) (b : ℝ) :
    |a - b| ≤ (∫ x, |p x * a - q x * b| ∂μ) ∧
    a / 2 * (∫ x, |p x - q x| ∂μ) ≤ ∫ x, |p x * a - q x * b| ∂μ := by
  have hp := integrable_of_integral_eq_one hpm
  have hi := integrable_of_integral_eq_one hqm
  let D := fun x => |p x * a - q x * b|
  have hd : Integrable D μ := ((hp.mul_const a).sub (hi.mul_const b)).abs
  have h₁ : |a-b| ≤ ∫ x, D x ∂μ := by
    have hu := norm_integral_le_integral_norm (μ := μ) (fun x => p x * a - q x * b)
    rw [integral_sub (hp.mul_const _) (hi.mul_const _), integral_mul_const,
      integral_mul_const, hpm, hqm, one_mul, one_mul] at hu
    simpa only [Real.norm_eq_abs, D] using hu
  have h₂ : a * (∫ x, |p x - q x| ∂μ) ≤ (∫ x, D x ∂μ) + |a-b| := by
    have hj : Integrable (fun x => D x + q x * |a-b|) μ := hd.add (hi.mul_const _)
    rw [← integral_const_mul]
    refine (integral_mono_ae ((hp.sub hi).abs.const_mul _) hj ?_).trans_eq ?_
    · filter_upwards [hq] with x hx
      change a * |p x - q x| ≤ |p x * a - q x * b| + q x * |a-b|
      have he : a * (p x - q x) = (p x * a - q x * b) - q x * (a - b) := by ring
      have h := (congrArg abs he).le.trans (abs_sub _ _)
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hx] using h
    rw [integral_add hd (hi.mul_const _), integral_mul_const, hqm, one_mul]
  refine ⟨h₁, ?_⟩
  change a / 2 * (∫ x, |p x - q x| ∂μ) ≤ ∫ x, D x ∂μ
  linarith only [h₁, h₂]

end JabinWang
