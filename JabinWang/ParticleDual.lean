import JabinWang.LogMoment
import JabinWang.ParticleKL
import JabinWang.EntropyDual

/-!
# Variational bounds for the normalized particle entropy

The test cost is the log moment under the product of the reference
laws. The converse bound deduces finiteness and an upper bound on KL
from all bounded measurable tests.
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {p φ : (Fin N → X) → ℝ} {r : X → ℝ}

theorem integral_product_test (hr : ∀ x, 0 ≤ r x) (hm : Measurable r)
    (hn : ∫ x, r x ∂μ = 1) (φ : (Fin N → X) → ℝ) :
    (∫ x, φ x ∂Measure.pi fun _ => μ.withDensity (fun x => ENNReal.ofReal (r x))) =
      ∫ x, productDensity N r x * φ x ∂Measure.pi fun _ => μ := by
  rw [← withDensity_productDensity N hr hm hn,
    integral_withDensity_eq_integral_toReal_smul (measurable_productDensity N hm).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (productDensity_nonneg N hr x), smul_eq_mul])

theorem particleKL_log_test (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hn : ∫ y, r y ∂μ = 1)
    (hfin : particleKL μ p r ≠ ∞) (hφ : BoundedObservable φ) :
    (∫ x, p x * φ x ∂Measure.pi fun _ => μ) ≤
      N * (particleKL μ p r).toReal +
        logMoment (Measure.pi fun _ : Fin N => μ.withDensity (fun x => ENNReal.ofReal (r x))) φ := by
  have hpos (x) : 0 < productDensity N r x := Finset.prod_pos fun i _ => hr (x i)
  have hn' := integral_productDensity N hn
  obtain ⟨hi, he⟩ := particleKL_formula hN hp hm (ae_of_all _ hr) hn
  have hx := hφ.exponential.weighted (integrable_of_integral_eq_one hn')
  have hh := entropy_inequality_densities (N := 1) zero_lt_one (η := 1) zero_lt_one
    hp (ae_of_all _ fun x => (hpos x).le) hm hn'
    (ae_of_all _ fun x hv => ((hpos x).ne' hv).elim) (hi.mp hfin)
    (hφ.weighted (integrable_of_integral_eq_one hm)) (by simpa using hx)
  have hk : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [he, particleEntropy, normalizedRelativeEntropy, mul_div_cancel₀ _ hk,
    logMoment, integral_product_test (fun y => (hr y).le) hMr hn]
  simpa [normalizedRelativeEntropy] using hh

theorem particleKL_le_of_log_tests {B : ℝ} (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hn : ∫ y, r y ∂μ = 1)
    (hb : ∀ φ, BoundedObservable φ → (∫ x, p x * φ x ∂Measure.pi fun _ => μ) ≤ N * B +
      logMoment (Measure.pi fun _ : Fin N => μ.withDensity (fun x => ENNReal.ofReal (r x))) φ) :
    particleKL μ p r ≤ ENNReal.ofReal B := by
  have hpos (x) : 0 < productDensity N r x := Finset.prod_pos fun i _ => hr (x i)
  have hr0 (x) := (hr x).le
  haveI := isProbabilityMeasure_withDensity_of_mass hr0 hn
  have hu := entropy_of_test_bound (B := N * B) hp (ae_of_all _ hpos) hm
    (integral_productDensity N hn) hMp (measurable_productDensity N hMr) (by
      intro ψ hmψ hbound
      have hψ : BoundedObservable ψ := ⟨hmψ, hbound⟩
      have hi := integral_exp_pos (hψ.exponential.integrable
        (Measure.pi fun _ => μ.withDensity fun y => ENNReal.ofReal (r y)))
      have h := hb ψ hψ
      rw [logMoment, integral_product_test hr0 hMr hn] at h
      rw [integral_product_test hr0 hMr hn] at hi
      unfold entropyTest
      linarith only [h, log_le_sub_one_of_pos hi])
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨hf, he⟩ := particleKL_formula hN hp hm (ae_of_all _ hr) hn
  rw [← ENNReal.ofReal_toReal (hf.mpr hu.1), he, particleEntropy, normalizedRelativeEntropy]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hu.2 (Nat.cast_nonneg N)).trans_eq
    (mul_div_cancel_left₀ B hne))

end JabinWang
