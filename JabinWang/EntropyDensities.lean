import JabinWang.Entropy
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Relative entropy of two densities

Equation (11) and Lemma 1 of Jabin and Wang use densities `ρ` and `σ` with
respect to a common measure `ν`. We work in the finite-entropy case. The
support hypothesis ensures that the likelihood ratio recovers `ρ` even on
the zero set of `σ`, where Lean defines division by zero to be zero.
-/

namespace JabinWang

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {ρ σ Φ : Ω → ℝ} {N : ℕ} {η : ℝ}

/-- Equation (11), the relative entropy per particle with a common base measure. -/
noncomputable def normalizedRelativeEntropy (N : ℕ) (ν : Measure Ω) (ρ σ : Ω → ℝ) : ℝ :=
  (∫ x, ρ x * Real.log (ρ x / σ x) ∂ν) / N

/-- Change the measure for a real integral and its integrability condition together. -/
private theorem density_change (hσ : ∀ᵐ x ∂ν, 0 ≤ σ x) (hmσ : ∫ x, σ x ∂ν = 1)
    (u v : Ω → ℝ) (h : ∀ᵐ x ∂ν, σ x * u x = v x) :
    (∫ x, u x ∂ν.withDensity (fun x => ENNReal.ofReal (σ x))) = (∫ x, v x ∂ν) ∧
    (Integrable u (ν.withDensity fun x => ENNReal.ofReal (σ x)) ↔ Integrable v ν) := by
  have hm := (integrable_of_integral_eq_one hmσ).aemeasurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂ν, ENNReal.ofReal (σ x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (ENNReal.ofReal (σ x)).toReal • u x) =ᵐ[ν] v := by
    filter_upwards [hσ, h] with x hx hv
    rwa [ENNReal.toReal_ofReal hx, smul_eq_mul]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfin,
    integrable_withDensity_iff_integrable_smul₀' hm hfin]
  exact ⟨integral_congr_ae heq, integrable_congr heq⟩

/-- Integrating a weighted observable under the reference law recovers the particle law. -/
theorem ratio_change (hσ : ∀ᵐ x ∂ν, 0 ≤ σ x) (hmσ : ∫ x, σ x ∂ν = 1)
    (hac : ∀ᵐ x ∂ν, σ x = 0 → ρ x = 0) (u : Ω → ℝ) :
    (∫ x, ρ x / σ x * u x ∂ν.withDensity (fun x => ENNReal.ofReal (σ x))) =
      (∫ x, ρ x * u x ∂ν) ∧
    (Integrable (fun x => ρ x / σ x * u x) (ν.withDensity fun x => ENNReal.ofReal (σ x)) ↔
      Integrable (fun x => ρ x * u x) ν) := by
  apply density_change hσ hmσ
  filter_upwards [hac] with x hx
  by_cases hz : σ x = 0
  · simp [hz, hx hz]
  · rw [← mul_assoc, mul_comm (σ x), div_mul_cancel₀ _ hz]

/-- Computing the entropy of the likelihood ratio under the reference law gives (11). -/
theorem normalizedEntropy_ratio_eq (hσ : ∀ᵐ x ∂ν, 0 ≤ σ x) (hmσ : ∫ x, σ x ∂ν = 1)
    (hac : ∀ᵐ x ∂ν, σ x = 0 → ρ x = 0) :
    normalizedEntropy N (ν.withDensity fun x => ENNReal.ofReal (σ x)) (fun x => ρ x / σ x) =
      normalizedRelativeEntropy N ν ρ σ := by
  unfold normalizedEntropy normalizedRelativeEntropy
  rw [(ratio_change hσ hmσ hac (fun x => Real.log (ρ x / σ x))).1]

/-- The density ratio is a probability density with finite entropy under
the reference law. The support condition is only needed on its zero set. -/
theorem finiteEntropyDensity_ratio
    (hρ : ∀ᵐ x ∂ν, 0 ≤ ρ x) (hσ : ∀ᵐ x ∂ν, 0 ≤ σ x)
    (hmρ : ∫ x, ρ x ∂ν = 1) (hmσ : ∫ x, σ x ∂ν = 1)
    (hac : ∀ᵐ x ∂ν, σ x = 0 → ρ x = 0)
    (he : Integrable (fun x => ρ x * Real.log (ρ x / σ x)) ν) :
    FiniteEntropyDensity (ν.withDensity fun x => ENNReal.ofReal (σ x)) (fun x => ρ x / σ x) := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (σ x))
  let f := fun x => ρ x / σ x
  have hf : ∀ᵐ x ∂μ, 0 ≤ f x := by
    apply (withDensity_absolutelyContinuous ν _).ae_le
    filter_upwards [hρ, hσ] with x hx hy
    exact div_nonneg hx hy
  have hm : ∫ x, f x ∂μ = 1 := by
    simpa [μ, f, hmρ] using (ratio_change hσ hmσ hac (fun _ => 1)).1
  have Hlog := ratio_change hσ hmσ hac (fun x => Real.log (ρ x / σ x))
  exact ⟨hf, hm, Hlog.2.mpr he⟩

/-- Lemma 1 with integrability hypotheses that also allow unbounded observables. -/
theorem entropy_inequality_densities (hN : 0 < N) (hη : 0 < η)
    (hρ : ∀ᵐ x ∂ν, 0 ≤ ρ x) (hσ : ∀ᵐ x ∂ν, 0 ≤ σ x)
    (hmρ : ∫ x, ρ x ∂ν = 1) (hmσ : ∫ x, σ x ∂ν = 1)
    (hac : ∀ᵐ x ∂ν, σ x = 0 → ρ x = 0)
    (he : Integrable (fun x => ρ x * Real.log (ρ x / σ x)) ν)
    (ho : Integrable (fun x => ρ x * Φ x) ν)
    (hexp : Integrable (fun x => σ x * Real.exp (N * η * Φ x)) ν) :
    (∫ x, ρ x * Φ x ∂ν) ≤ (normalizedRelativeEntropy N ν ρ σ +
      Real.log (∫ x, σ x * Real.exp (N * η * Φ x) ∂ν) / N) / η := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (σ x))
  let f := fun x => ρ x / σ x
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hmσ) hσ,
      hmσ, ENNReal.ofReal_one]
  have hf := finiteEntropyDensity_ratio hρ hσ hmρ hmσ hac he
  have Hobs := ratio_change hσ hmσ hac Φ
  have Hexp := density_change hσ hmσ (fun x => Real.exp (N * η * Φ x))
    (fun x => σ x * Real.exp (N * η * Φ x)) (ae_of_all _ fun _ => rfl)
  have H := entropy_inequality (μ := μ) (f := f) (Φ := Φ) hN hη
    hf.nonneg hf.mass hf.finite (Hobs.2.mpr ho) (Hexp.2.mpr hexp)
  dsimp only [μ, f] at H
  rwa [Hobs.1, normalizedEntropy_ratio_eq hσ hmσ hac, Hexp.1] at H

/-- Lemma 1 for the essentially bounded observables in the paper. -/
theorem entropy_inequality_densities_of_memLp (hN : 0 < N) (hη : 0 < η)
    (hρ : ∀ᵐ x ∂ν, 0 ≤ ρ x) (hσ : ∀ᵐ x ∂ν, 0 ≤ σ x)
    (hmρ : ∫ x, ρ x ∂ν = 1) (hmσ : ∫ x, σ x ∂ν = 1)
    (hac : ∀ᵐ x ∂ν, σ x = 0 → ρ x = 0)
    (he : Integrable (fun x => ρ x * Real.log (ρ x / σ x)) ν) (hΦ : MemLp Φ ∞ ν) :
    (∫ x, ρ x * Φ x ∂ν) ≤ (normalizedRelativeEntropy N ν ρ σ +
      Real.log (∫ x, σ x * Real.exp (N * η * Φ x) ∂ν) / N) / η := by
  refine entropy_inequality_densities hN hη hρ hσ hmρ hmσ hac he
    ((integrable_of_integral_eq_one hmρ).mul_of_top_left hΦ) ?_
  have hb := hΦ.eLpNorm_lt_top
  rw [eLpNorm_exponent_top] at hb
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hb
  have hexp : MemLp (fun x => Real.exp (N * η * Φ x)) ∞ ν := by
    refine memLp_top_of_bound (hΦ.aemeasurable.const_mul (N * η)).exp.aestronglyMeasurable
      (Real.exp (N * η * C)) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hη.le)
    exact (le_abs_self _).trans (by simpa using NNReal.coe_le_coe.mpr hx)
  exact (integrable_of_integral_eq_one hmσ).mul_of_top_left hexp

end JabinWang
