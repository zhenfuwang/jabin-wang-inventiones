import JabinWang.VacuumEntropy

/-!
# Exact entropy lost by observing a probability density
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p q : X → ℝ} {u v : Y → ℝ} {P : X → Y}

namespace DensityImage

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (h : DensityImage μ ν P p u) (hp : FiniteEntropyDensity μ p)
include h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem dominated : DominatedDensities μ p (fun x => u (P x)) :=
  ⟨h.input,h.measurable.comp h.preserves.measurable,h.nonneg,
    ae_of_all _ fun _ => h.positive _,h.mass,
    (integral_preserving h.preserves h.measurable).trans h.normalized,h.vacuum⟩

include hp

theorem entropy :
    FiniteEntropyDensity ν u ∧
    (∫ y, u y * Real.log (u y) ∂ν) ≤ ∫ x, p x * Real.log (p x) ∂μ := by
  have hn := ae_of_all ν h.positive
  have hv := entropy_of_test_bound (B := ∫ x, p x * Real.log (p x) ∂μ)
    hn (ae_of_all ν fun _ => (zero_lt_one : (0:ℝ) < 1)) h.normalized (by simp) h.measurable
    measurable_const fun f hf hb => by
      rw [← h.test hf]
      simpa only [div_one] using entropyTest_le hp.nonneg
        (ae_of_all μ fun _ => (zero_lt_one : (0:ℝ) < 1)) hp.mass (by simp)
        (by simpa only [div_one] using hp.finite) (hf.comp h.preserves.measurable)
        (by obtain ⟨C,hC⟩ := hb; exact ⟨C,fun _ => hC _⟩)
  simp only [div_one] at hv
  exact ⟨⟨hn,h.normalized,hv.1⟩,hv.2⟩

theorem conditional :
    Integrable (fun x => p x * Real.log (p x / u (P x))) μ ∧
    (∫ x, p x * Real.log (p x / u (P x)) ∂μ) =
      (∫ x, p x * Real.log (p x) ∂μ) - ∫ y, u y * Real.log (u y) ∂ν := by
  have hi := (h.pair_integrable h.measurable.log).mpr (h.entropy hp).1.finite
  have he : (fun x => p x * Real.log (p x / u (P x))) =ᵐ[μ]
      fun x => p x * Real.log (p x) - p x * Real.log (u (P x)) := by
    filter_upwards [h.vacuum] with x hx
    by_cases hz : p x = 0
    · simp [hz]
    rw [Real.log_div hz (mt hx hz),mul_sub]
  exact ⟨(hp.finite.sub hi).congr he.symm,(integral_congr_ae he).trans
    ((integral_sub hp.finite hi).trans (congrArg (_ - ·) (h.pair h.measurable.log)))⟩

theorem relative :
    densityKL μ p (fun x => u (P x)) ≠ ∞ ∧
    (densityKL μ p (fun x => u (P x))).toReal =
      (absoluteKL μ p).toReal - (absoluteKL ν u).toReal := by
  obtain ⟨hi,he⟩ := h.conditional hp
  rw [(absoluteKL_formula h.nonneg h.mass).2,(absoluteKL_formula
    (ae_of_all _ h.positive) h.normalized).2]
  exact ⟨h.dominated.formula.1.mpr hi,h.dominated.formula.2.trans he⟩

/-- Chain rule with zero densities allowed, in extended relative entropy. -/
theorem chain : absoluteKL μ p =
    densityKL μ p (fun x => u (P x)) + absoluteKL ν u := by
  have hi := (absoluteKL_formula h.nonneg h.mass).1.mpr hp.finite
  have hj := (absoluteKL_formula (ae_of_all _ h.positive) h.normalized).1.mpr (h.entropy hp).1.finite
  obtain ⟨hf,he⟩ := h.relative hp
  apply (ENNReal.toReal_eq_toReal_iff' hi (ENNReal.add_ne_top.mpr ⟨hf,hj⟩)).mp
  rw [ENNReal.toReal_add hf hj,he,sub_add_cancel]

theorem loss :
    (∫ x, ‖p x - u (P x)‖ ∂μ)^2 ≤
      2 * ((∫ x, p x * Real.log (p x) ∂μ) - ∫ y, u y * Real.log (u y) ∂ν) := by
  obtain ⟨hi,he⟩ := h.conditional hp
  rw [← he]
  exact h.dominated.pinsker hi

end DensityImage

end JabinWang
