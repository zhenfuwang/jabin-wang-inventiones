import JabinWang.TensorVariance

/-!
# A lower bound of order √k for a small product perturbation

The observable sum is unbounded as k increases. Two scalar squares
control the loss from its large values using only a second moment of
the likelihood ratio and a fourth moment of the sum.
-/

namespace JabinWang
open MeasureTheory Real

private theorem weighted_test_pointwise {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (u v : ℝ) :
    8 * k * a * (u * v) ≤ 8 * k * a * √k * |u| + k * u ^ 2 + a ^ 2 * v ^ 4 := by
  have h₁ := mul_nonneg (by positivity : 0 ≤ 2 * √k * a * |u|) (sq_nonneg (|v| - 2 * √k))
  have h₂ := sq_nonneg (√k * |u| - a * v ^ 2)
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (u * v)) (by positivity : 0 ≤ 8 * k * a)
  rw [abs_mul] at h₃
  rw [← Real.sq_sqrt hk] at h₃
  rw [sub_sq, sq_abs v] at h₁
  rw [sub_sq, mul_pow, sq_abs u] at h₂
  rw [← Real.sq_sqrt hk]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  linarith only [h₁, h₂, h₃]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a : ℝ} {k : ℕ}

/-- A lower bound for the unnormalized L¹ distance, with the
observation scale and the particle count explicit. -/
theorem CenteredMode.tensor_lower (h : CenteredMode μ φ) (hk : 0 < k) (ha : 0 < a)
    (ha' : a ≤ 1) (hsmall : k * a ^ 2 ≤ 1) :
    √k * a / 4 ≤ ∫ x, |productDensity k (tilt φ a) x - 1| ∂Measure.pi fun _ => μ := by
  let m := Measure.pi (fun _ : Fin k => μ)
  let D := fun x => productDensity k (tilt φ a) x - 1
  let S := tensorSum k φ
  have hD : BoundedObservable D := ((h.tilted a).tensor k).sub_const 1
  have hS : BoundedObservable S := h.observable.tensorSum k
  have hi := hS.weighted (hD.integrable m)
  have hu := (hD.integrable m).abs
  have hv := (hD.pow 2).integrable m
  have hw := (hS.pow 4).integrable m
  have hA := hu.const_mul (8 * (k : ℝ) * a * √k)
  have hB := hv.const_mul (k : ℝ)
  have hC := hw.const_mul (a ^ 2)
  have hAB : Integrable (fun x => 8 * k * a * √k * |D x| + k * D x ^ 2) m := hA.add hB
  have htest : (∫ x, 8 * k * a * (D x * S x) ∂m) ≤
      ∫ x, 8 * k * a * √k * |D x| + k * D x ^ 2 + a ^ 2 * S x ^ 4 ∂m :=
    integral_mono (hi.const_mul _) (hAB.add hC) fun x =>
      weighted_test_pointwise ha.le (Nat.cast_nonneg k) _ _
  rw [integral_const_mul, integral_add hAB hC, integral_add hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul] at htest
  have hDS : (∫ x, D x * S x ∂m) = k * (a / 2) := h.tensor_test ha.le ha' k
  have hD₂ : (∫ x, D x ^ 2 ∂m) ≤ k * a ^ 2 := h.tensor_variance hsmall
  have hS₄ : (∫ x, S x ^ 4 ∂m) ≤ (k : ℝ) ^ 2 := (h.moments k).2
  rw [hDS] at htest
  change √k * a / 4 ≤ ∫ x, |D x| ∂m
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8 * (k : ℝ) * a * √k)
  have hu' : 8 * k * a * √k * (√k * a / 4) = 2 * (k : ℝ) ^ 2 * a ^ 2 := by
    calc
      _ = 2 * k * a ^ 2 * (√k)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]; ring
  rw [hu']
  linarith only [htest, mul_le_mul_of_nonneg_left hD₂ (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hS₄ (sq_nonneg a)]

end JabinWang
