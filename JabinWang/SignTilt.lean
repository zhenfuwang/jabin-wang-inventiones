import JabinWang.FairSign
import JabinWang.TensorPerturbation
import JabinWang.TiltedPairs

/-!
# An explicit comparison law for a two-valued interaction
-/

namespace JabinWang
open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {N : ℕ}

/-- Relative entropy of a sign with mean a against a symmetric sign. -/
noncomputable def signEntropy (a : ℝ) :=
  ((1 + a) * log (1 + a) + (1 - a) * log (1 - a)) / 2

noncomputable def signTilt (μ : Measure X) (φ : X → ℝ) (a : ℝ) :=
  lawOfDensity μ (tilt φ a)

namespace FairSign

omit [IsProbabilityMeasure μ] in
theorem density_nonneg (h : FairSign μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) (x : X) :
    0 ≤ tilt φ a x := by
  rcases h.cases x with hx|hx <;> unfold tilt <;> rw [hx] <;> linarith

omit [IsProbabilityMeasure μ] in
theorem density_measurable (h : FairSign μ φ) (a : ℝ) : Measurable (tilt φ a) :=
  measurable_const.add (h.measurable.const_mul a)

theorem mass (h : FairSign μ φ) (a : ℝ) : ∫ x, tilt φ a x ∂μ = 1 := by
  have ht := h.average (fun t => 1 + a * t)
  exact ht.trans (by ring)

theorem tilted_probability (h : FairSign μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    IsProbabilityMeasure (signTilt μ φ a) :=
  lawOfDensity_probability (ae_of_all _ (h.density_nonneg ha ha')) (h.mass a)

theorem finite (h : FairSign μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    FiniteEntropyDensity μ (tilt φ a) := by
  refine ⟨ae_of_all _ (h.density_nonneg ha ha'),h.mass a,?_⟩
  have hm := h.density_measurable a
  refine Integrable.of_bound (hm.mul hm.log).aestronglyMeasurable
    (max |(1 + a) * log (1 + a)| |(1 - a) * log (1 - a)|) ?_
  filter_upwards with x
  rcases h.cases x with hx|hx
  · simp [tilt,hx,Real.norm_eq_abs]
  · simp [tilt,hx,Real.norm_eq_abs,sub_eq_add_neg]

theorem tilt_kl (h : FairSign μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    klDiv (signTilt μ φ a) μ ≠ ∞ ∧ (klDiv (signTilt μ φ a) μ).toReal = signEntropy a := by
  have hf := h.finite ha ha'
  obtain ⟨hi,he⟩ := absoluteKL_formula hf.nonneg hf.mass
  have hh : absoluteKL μ (tilt φ a) = klDiv (signTilt μ φ a) μ := by
    simp [absoluteKL,densityKL,signTilt,lawOfDensity]
  rw [← hh]
  refine ⟨hi.mpr hf.finite,he.trans ?_⟩
  simpa [tilt,signEntropy,sub_eq_add_neg] using
    h.average (fun t => (1 + a * t) * log (1 + a * t))

theorem tilted_mean (h : FairSign μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ x, φ x ∂signTilt μ φ a) = a := by
  rw [signTilt,lawOfDensity,integral_withDensity_eq_integral_toReal_smul
    (h.density_measurable a).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.density_nonneg ha ha' _),smul_eq_mul]
  exact (h.average (fun t => (1 + a * t) * t)).trans (by ring)

theorem tilted_interaction (h : FairSign μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) (b : ℝ) :
    populationInteraction (signTilt μ φ a) (rankInteraction b φ) = b * a ^ 2 := by
  haveI := h.tilted_probability ha ha'
  unfold populationInteraction
  simp only [Function.uncurry,rankInteraction]
  rw [integral_prod_mul (fun x => b * φ x) φ,integral_const_mul,h.tilted_mean ha ha']
  ring

end FairSign

end JabinWang
