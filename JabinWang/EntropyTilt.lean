import JabinWang.TensorKL
import JabinWang.DensityOverlap

/-!
# Tilting an independent sample by a law of finite relative entropy
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

theorem finiteKL_density (hD : klDiv ν μ ≠ ∞) :
    ∃ p : X → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      FiniteEntropyDensity μ p ∧ lawOfDensity μ p = ν ∧ absoluteKL μ p = klDiv ν μ := by
  have ha := (klDiv_ne_top_iff.mp hD).1
  let p (x : X) := (ν.rnDeriv μ x).toReal
  have hp (x) : 0 ≤ p x := ENNReal.toReal_nonneg
  have he : lawOfDensity μ p = ν := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ ha)
    filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hm : ∫ x, p x ∂μ = 1 := by
    simpa [p] using integral_rnDeriv_smul (f := fun _ => (1 : ℝ)) ha
  have hkl : absoluteKL μ p = klDiv ν μ := by
    change klDiv (lawOfDensity μ p) (μ.withDensity fun _ => ENNReal.ofReal 1) = _
    rw [he]
    simp
  have hf := (absoluteKL_formula (ae_of_all _ hp) hm).1.mp (hkl ▸ hD)
  exact ⟨p,(Measure.measurable_rnDeriv ν μ).ennreal_toReal,hp,
    ⟨ae_of_all _ hp,hm,hf⟩,he,hkl⟩

theorem FiniteEntropyDensity.iid (hf : FiniteEntropyDensity μ p) (hp : ∀ x, 0 ≤ p x)
    (hm : Measurable p) (hN : 0 < N) :
    FiniteEntropyDensity (Measure.pi fun _ => μ) (productDensity N p) ∧
    normalizedEntropy N (Measure.pi fun _ => μ) (productDensity N p) = (absoluteKL μ p).toReal := by
  have hn : ∫ _ : X, (1 : ℝ) ∂μ = 1 := by simp
  have hr : ∀ᵐ _ : X ∂μ, (0 : ℝ) < 1 := ae_of_all _ fun _ => one_pos
  have hz := ae_of_all (Measure.pi (fun _ : Fin N => μ)) (productDensity_nonneg N hp)
  have hmass := integral_productDensity N hf.mass
  have he : particleKL μ (productDensity N p) (fun _ => 1) = absoluteKL μ p :=
    particleKL_tensor_of_measurable hN hp hm hr hf.mass hn
  have hkl := (absoluteKL_formula hf.nonneg hf.mass).1.mpr hf.finite
  obtain ⟨hi,heq⟩ := particleKL_formula hN hz hmass hr hn
  rw [he] at hi heq
  refine ⟨⟨hz,hmass,?_⟩,?_⟩
  · simpa [productDensity] using hi.mp hkl
  · simpa [particleEntropy,normalizedRelativeEntropy,normalizedEntropy,productDensity] using heq.symm

end JabinWang
