import JabinWang.TensorKL
import JabinWang.ParticlePinsker

/-!
# Lower bounds from one-particle observations

One bounded observable suffices to certify a lower bound on the
normalized relative entropy of an independent particle law.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {p r φ : X → ℝ}

theorem densityKL_observation (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hm : ∫ x, p x ∂μ = 1) (hr : ∀ x, 0 < r x) (hMr : Measurable r)
    (hn : ∫ x, r x ∂μ = 1) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal (((∫ x, p x * φ x ∂μ) - ∫ x, r x * φ x ∂μ) ^ 2 / 2) ≤ densityKL μ p r := by
  by_cases hi : densityKL μ p r = ∞
  · rw [hi]
    exact le_top
  obtain ⟨hf, he⟩ := densityKL_formula hp (ae_of_all _ hr) hm hn
  let ν := μ.withDensity (fun x => ENNReal.ofReal (r x))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_mass (fun x => (hr x).le) hn
  have hw (g : X → ℝ) : (∫ x, g x ∂ν) = ∫ x, r x * g x ∂μ := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hMr.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hr _).le, smul_eq_mul]
  have hh : ((∫ x, p x * φ x ∂μ) - ∫ x, φ x ∂ν) ^ 2 ≤ 2 * (densityKL μ p r).toReal := by
    refine test_gap_sq_le hm hφ hb (fun ψ hψ => ?_)
    have ha := entropy_inequality_densities (N := 1) zero_lt_one (η := 1) zero_lt_one hp
      (ae_of_all _ fun x => (hr x).le) hm hn (ae_of_all _ fun x hx => ((hr x).ne' hx).elim)
      (hf.mp hi) (hψ.weighted (integrable_of_integral_eq_one hm))
      (by simpa using hψ.exponential.weighted (integrable_of_integral_eq_one hn))
    rw [he, logMoment, hw]
    simpa [normalizedRelativeEntropy] using ha
  rw [hw] at hh
  apply (ENNReal.ofReal_le_iff_le_toReal hi).mpr
  linarith

theorem particleKL_tensor_observation (hN : 0 < N) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hm : ∫ x, p x ∂μ = 1) (hr : ∀ x, 0 < r x) (hMr : Measurable r)
    (hn : ∫ x, r x ∂μ = 1) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal (((∫ x, p x * φ x ∂μ) - ∫ x, r x * φ x ∂μ) ^ 2 / 2) ≤
      particleKL μ (productDensity N p) r := by
  rw [particleKL_tensor hN hp (ae_of_all _ hr) hm hn]
  exact densityKL_observation hp hm hr hMr hn hφ hb

end JabinWang
