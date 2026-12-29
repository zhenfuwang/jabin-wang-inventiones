import JabinWang.JFA.TensorStart
import JabinWang.JFA.Mixture

/-!
# Bounded changes of density for a product initial law

The bound on each likelihood may depend on the particle count. This
suffices for the initial entropy and moment assumptions. A relative
entropy calculation is made with respect to the product probability.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {p g : Z → ℝ}
    {N : ℕ} {a : (Fin N → Z) → ℝ}

theorem finite_of_bound [IsProbabilityMeasure m] (hp : Density m p)
    (hb : ∃ C, ∀ z, p z ≤ C) : FiniteEntropyDensity m p := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  exact ⟨hp.ae_nonneg,hp.mass,Integrable.of_bound
    (hp.measurable.mul hp.measurable.log).aestronglyMeasurable D
    (ae_of_all _ fun z => hD (p z) ⟨hp.nonneg z,hC z⟩)⟩

theorem density_product (hp : Density m p) (hg : Density (lawOfDensity m p) g) :
    Density m (p * g) :=
  ⟨hp.measurable.mul hg.measurable,fun z => mul_nonneg (hp.nonneg z) (hg.nonneg z),
    (hp.integral g).symm.trans hg.mass⟩

theorem measure_product (hp : Density m p) (hg : Measurable g) :
    lawOfDensity m (p * g) = lawOfDensity (lawOfDensity m p) g := by
  rw [lawOfDensity,lawOfDensity,lawOfDensity,
    ← withDensity_mul _ hp.measurable.ennreal_ofReal hg.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun z => ENNReal.ofReal_mul (hp.nonneg z))

theorem entropy_product (hp : Density m p)
    (hi : Integrable (fun z => p z * Real.log (p z)) m)
    (hg : Density (lawOfDensity m p) g) (hb : ∃ C, ∀ z, g z ≤ C) :
    Integrable (fun z => (p * g) z * Real.log ((p * g) z)) m := by
  haveI := hp.probability
  have hf := (finite_of_bound hg hb).finite
  obtain ⟨C,hC⟩ := hb
  have hu := hi.bdd_mul hg.measurable.aestronglyMeasurable
    ⟨C,fun z => (Real.norm_of_nonneg (hg.nonneg z)).le.trans (hC z)⟩
  refine (hu.add ((hp.weighted _).mp hf)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply,Pi.mul_apply]
  by_cases h : p z = 0
  · simp [h]
  by_cases h' : g z = 0
  · simp [h']
  rw [Real.log_mul h h']
  ring

variable [SigmaFinite m]

def reweight (p : Z → ℝ) (a : (Fin N → Z) → ℝ) := productDensity N p * a

theorem reweight_law (hp : Density m p) (ha : Measurable a) :
    lawOfDensity (iid m N) (reweight p a) =
      lawOfDensity (iid (lawOfDensity m p) N) a := by
  rw [reweight,measure_product (hp.tensor N) ha,hp.tensor_law]

theorem reweight_relative (hp : Density m p) (ha : Measurable a) :
    particleKL m (reweight p a) p = particleKL (lawOfDensity m p) a (fun _ => 1) := by
  have h1 : productDensity N (fun _ : Z => (1 : ℝ)) = fun _ => 1 := by
    funext z
    simp [productDensity]
  change InformationTheory.klDiv (lawOfDensity (iid m N) (reweight p a))
    (lawOfDensity (iid m N) (productDensity N p)) / N =
    InformationTheory.klDiv (lawOfDensity (iid (lawOfDensity m p) N) a)
      (lawOfDensity _ (productDensity N (fun _ => 1))) / N
  rw [reweight_law hp ha,hp.tensor_law,h1]
  simp [lawOfDensity]

end
end JabinWang.JFA.Examples
