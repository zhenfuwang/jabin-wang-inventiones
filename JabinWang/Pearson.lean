import JabinWang.TensorKL

/-!
# Initial entropy from a squared density error

The Pearson chi-squared divergence controls relative entropy. The
integrability hypothesis on the quadratic expression already implies
finiteness of the logarithmic integral, including at zeros of p.
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p r : X → ℝ} {N : ℕ}

theorem log_ratio_variance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * log (x / y) + y - x ∧ x * log (x / y) + y - x ≤ (x - y) ^ 2 / y := by
  rcases hx.eq_or_lt with he | he
  · subst x
    simp [hy.le, sq, mul_div_cancel_right₀ _ hy.ne']
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (mul_le_entropy_exp (div_nonneg hx hy.le) 0 zero_lt_one) hy.le
    simp only [log_one, exp_zero, zero_sub, div_one, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hy.ne'] at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos he hy)) hx
    calc
      _ ≤ x * (x / y - 1) + y - x := by linarith
      _ = _ := by field_simp; ring

theorem densityKL_le_pearson [SigmaFinite μ] (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hm : ∫ x, p x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1)
    (hi : Integrable (fun x => (p x - r x) ^ 2 / r x) μ) :
    densityKL μ p r ≤ ENNReal.ofReal (∫ x, (p x - r x) ^ 2 / r x ∂μ) := by
  have hpi := integrable_of_integral_eq_one hm
  have hri := integrable_of_integral_eq_one hn
  let g x := p x * log (p x / r x) + r x - p x
  have hg : Integrable g μ := by
    refine hi.mono' ?_ ?_
    · exact ((hpi.aemeasurable.mul (hpi.aemeasurable.div hri.aemeasurable).log).add
        hri.aemeasurable |>.sub hpi.aemeasurable).aestronglyMeasurable
    · filter_upwards [hp, hr] with x hx hy
      have h := log_ratio_variance hx hy
      exact (Real.norm_of_nonneg h.1).trans_le h.2
  have he : Integrable (fun x => p x * log (p x / r x)) μ := by
    refine ((hg.add hpi).sub hri).congr (ae_of_all _ fun x => ?_)
    simp [g]
  have hb : (∫ x, g x ∂μ) ≤ ∫ x, (p x - r x)^2 / r x ∂μ := by
    refine integral_mono_ae hg hi ?_
    filter_upwards [hp, hr] with x hx hy
    exact (log_ratio_variance hx hy).2
  unfold g at hb
  have hej : Integrable (fun x => p x * log (p x / r x) + r x) μ := he.add hri
  rw [integral_sub hej hpi, integral_add he hri, hm, hn, add_sub_cancel_right] at hb
  obtain ⟨hf, hf'⟩ := densityKL_formula hp hr hm hn
  exact (ENNReal.ofReal_toReal (hf.mpr he)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hf'.trans_le hb))

theorem particleKL_tensor_le_pearson [IsProbabilityMeasure μ] (hN : 0 < N)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hr : ∀ᵐ x ∂μ, 0 < r x)
    (hm : ∫ x, p x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1)
    (hi : Integrable (fun x => (p x - r x) ^ 2 / r x) μ) :
    particleKL μ (productDensity N p) r ≤ ENNReal.ofReal (∫ x, (p x - r x) ^ 2 / r x ∂μ) :=
  (particleKL_tensor hN hp hr hm hn).trans_le (densityKL_le_pearson hp hr hm hn hi)

end JabinWang
