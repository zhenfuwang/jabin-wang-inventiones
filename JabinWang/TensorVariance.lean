import JabinWang.TensorPerturbation

/-!
# Second moment of the likelihood ratio of k independent observations

The correction to the second moment is at most k a² uniformly
through the range k a² ≤ 1.
-/

namespace JabinWang
open MeasureTheory Real Finset

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a : ℝ} {k : ℕ}

theorem BoundedObservable.tensor (h : BoundedObservable φ) (k : ℕ) :
    BoundedObservable (productDensity k φ) := by
  obtain ⟨B, hb⟩ := h.bounded
  refine ⟨measurable_productDensity k h.measurable, B ^ k, fun x => ?_⟩
  rw [productDensity, abs_prod]
  exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb (x i))).trans_eq (by simp)

theorem small_power_variance (ha : k * a ^ 2 ≤ 1) :
    (1 + a ^ 2 / 2)^k - 1 ≤ k * a ^ 2 := by
  have h₁ : 1 + a ^ 2 / 2 ≤ exp (a ^ 2 / 2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ k
  rw [← Real.exp_nat_mul] at h₂
  have hx : (k : ℝ) * (a ^ 2 / 2) < 1 := by linarith
  have hb := h₂.trans (Real.exp_bound_div_one_sub_of_interval (by positivity) hx)
  apply sub_le_iff_le_add.mpr
  refine hb.trans ((div_le_iff₀ (sub_pos.mpr hx)).mpr ?_)
  nlinarith [mul_nonneg (by positivity : 0 ≤ k * a ^ 2) (sub_nonneg.mpr ha)]

namespace CenteredMode

theorem tensor_second (h : CenteredMode μ φ) (a : ℝ) (k : ℕ) :
    (∫ x, (productDensity k (tilt φ a) x - 1) ^ 2 ∂Measure.pi fun _ => μ) =
      (1 + a ^ 2 / 2)^k - 1 := by
  let P := productDensity k (tilt φ a)
  let m := Measure.pi (fun _ : Fin k => μ)
  have hb : BoundedObservable P := (h.tilted a).tensor k
  have hp := (hb.pow 2).integrable m
  have hi := (hb.integrable m).const_mul (2 : ℝ)
  have hf : Integrable (fun x => P x ^ 2 - 2 * P x) m := hp.sub hi
  have he : (∫ x, P x ^ 2 ∂m) = (1 + a ^ 2 / 2)^k := by
    simp only [P, productDensity, ← Finset.prod_pow]
    rw [integral_fintype_prod_eq_pow (fun x => tilt φ a x ^ 2), h.tilt_variance, Fintype.card_fin]
  have hm : (∫ x, P x ∂m) = 1 := integral_productDensity k (h.tilt_mass a)
  change (∫ x, (P x - 1)^2 ∂m) = _
  simp only [sub_sq, mul_one, one_pow]
  rw [integral_add hf (integrable_const _), integral_sub hp hi, integral_const_mul, hm, he]
  simp
  ring

theorem tensor_variance (h : CenteredMode μ φ) (ha : k * a ^ 2 ≤ 1) :
    (∫ x, (productDensity k (tilt φ a) x - 1) ^ 2 ∂Measure.pi fun _ => μ) ≤ k * a ^ 2 :=
  (h.tensor_second a k).trans_le (small_power_variance ha)

end CenteredMode
end JabinWang
