import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Entropy of probability densities as an extended integral

The Kullback-Leibler divergence of the induced measures distinguishes
a divergent entropy integral from a zero integral. For a positive
reference density, its finiteness is exactly the integrability condition
on the usual density formula. No strict positivity is needed for the
first density.
-/

namespace JabinWang
open MeasureTheory InformationTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {p q p' q' : Ω → ℝ}

noncomputable def densityKL (m : Measure Ω) (p q : Ω → ℝ) : ℝ≥0∞ :=
  klDiv (m.withDensity fun x => ENNReal.ofReal (p x))
    (m.withDensity fun x => ENNReal.ofReal (q x))

theorem densityKL_congr (hp : p =ᵐ[m] p') (hq : q =ᵐ[m] q') :
    densityKL m p q = densityKL m p' q' := by
  exact congrArg₂ klDiv (withDensity_congr_ae (hp.fun_comp ENNReal.ofReal))
    (withDensity_congr_ae (hq.fun_comp ENNReal.ofReal))

private theorem density_probability (hp : ∀ᵐ x ∂m, 0 ≤ p x) (hm : ∫ x, p x ∂m = 1) :
    IsProbabilityMeasure (m.withDensity fun x => ENNReal.ofReal (p x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hm) hp, hm,
    ENNReal.ofReal_one]

/-- Equality in the relative entropy lower bound requires no integrability
of the logarithm. Either probability density may vanish. -/
theorem densityKL_eq_zero_iff [SigmaFinite m] (hp : ∀ᵐ x ∂m, 0 ≤ p x)
    (hq : ∀ᵐ x ∂m, 0 ≤ q x) (hm : ∫ x, p x ∂m = 1) (hn : ∫ x, q x ∂m = 1) :
    densityKL m p q = 0 ↔ p =ᵐ[m] q := by
  haveI := density_probability hp hm
  haveI := density_probability hq hn
  have hp' := (integrable_of_integral_eq_one hm).aemeasurable.ennreal_ofReal
  have hq' := (integrable_of_integral_eq_one hn).aemeasurable.ennreal_ofReal
  rw [densityKL, klDiv_eq_zero_iff, withDensity_eq_iff_of_sigmaFinite hp' hq']
  refine ⟨fun he => ?_, fun he => he.fun_comp ENNReal.ofReal⟩
  filter_upwards [hp, hq, he] with x hx hy heq
  simpa only [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] using congrArg ENNReal.toReal heq

theorem densityKL_formula [SigmaFinite m]
    (hp : ∀ᵐ x ∂m, 0 ≤ p x) (hq : ∀ᵐ x ∂m, 0 < q x)
    (hm : ∫ x, p x ∂m = 1) (hn : ∫ x, q x ∂m = 1) :
    (densityKL m p q ≠ ∞ ↔ Integrable (fun x => p x * Real.log (p x / q x)) m) ∧
    (densityKL m p q).toReal = ∫ x, p x * Real.log (p x / q x) ∂m := by
  let μ := m.withDensity fun x => ENNReal.ofReal (p x)
  let ν := m.withDensity fun x => ENNReal.ofReal (q x)
  haveI : IsProbabilityMeasure μ := density_probability hp hm
  haveI : IsProbabilityMeasure ν := density_probability (hq.mono fun _ hx => hx.le) hn
  have hmp := (integrable_of_integral_eq_one hm).aemeasurable.ennreal_ofReal
  have hmq := (integrable_of_integral_eq_one hn).aemeasurable.ennreal_ofReal
  have hpos : ∀ᵐ x ∂m, ENNReal.ofReal (q x) ≠ 0 :=
    hq.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne'
  have hfin : ∀ᵐ x ∂m, ENNReal.ofReal (p x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hac : μ ≪ ν := (withDensity_absolutelyContinuous m _).trans
    (withDensity_absolutelyContinuous' hmq hpos)
  have hD := Measure.rnDeriv_withDensity_right μ m hmq hpos
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have hD' : μ.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (p x) := m.rnDeriv_withDensity₀ hmp
  have heq : (fun x => (ENNReal.ofReal (p x)).toReal • llr μ ν x) =ᵐ[m]
      fun x => p x * Real.log (p x / q x) := by
    filter_upwards [hp, hq, hD, hD'] with x hx hy hd hd'
    change μ.rnDeriv ν x = (ENNReal.ofReal (q x))⁻¹ * μ.rnDeriv m x at hd
    rw [smul_eq_mul, llr, hd, hd', ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy.le, div_eq_mul_inv, mul_comm (q x)⁻¹]
  change (klDiv μ ν ≠ ∞ ↔ _) ∧ (klDiv μ ν).toReal = _
  rw [klDiv_ne_top_iff, and_iff_right hac, toReal_klDiv_of_measure_eq hac (by simp)]
  rw [show μ = m.withDensity (fun x => ENNReal.ofReal (p x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul₀ hmp hfin,
    integrable_withDensity_iff_integrable_smul₀' hmp hfin]
  exact ⟨integrable_congr heq, integral_congr_ae heq⟩

/-- Unnormalized entropy relative to a probability volume. -/
noncomputable def absoluteKL (m : Measure Ω) (p : Ω → ℝ) : ℝ≥0∞ :=
  densityKL m p (fun _ => 1)

theorem absoluteKL_formula [IsProbabilityMeasure m]
    (hp : ∀ᵐ x ∂m, 0 ≤ p x) (hm : ∫ x, p x ∂m = 1) :
    (absoluteKL m p ≠ ∞ ↔ Integrable (fun x => p x * Real.log (p x)) m) ∧
    (absoluteKL m p).toReal = ∫ x, p x * Real.log (p x) ∂m := by
  simpa [absoluteKL] using densityKL_formula hp
    (q := fun _ => 1) (ae_of_all _ fun _ => one_pos) hm (by simp)

end JabinWang
