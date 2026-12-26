import JabinWang.LogMoment
import JabinWang.ProductDensity

/-!
# Marginals of a joint density

A list of distinct particle labels selects the observed coordinates.
Integrate over exactly the remaining coordinates as in (7). Fubini
then identifies the integral against every bounded measurable test.
-/

namespace JabinWang
open MeasureTheory Function
open scoped Classical

variable {N k : ℕ} {X : Type*} [MeasurableSpace X]
  {p q : (Fin N → X) → ℝ}

noncomputable def splitLabels (a : Fin k ↪ Fin N) :
    Fin k ⊕ {i // i ∉ Set.range a} ≃ Fin N :=
  (Equiv.sumCongr (Equiv.ofInjective a a.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range a))

noncomputable def splitParticles (a : Fin k ↪ Fin N) :
    (Fin N → X) ≃ᵐ (Fin k → X) × ({i // i ∉ Set.range a} → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin N => X) (splitLabels a)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => X))

theorem splitParticles_fst (a : Fin k ↪ Fin N) (x : Fin N → X) :
    (splitParticles a x).1 = x ∘ a := rfl

theorem splitParticles_symm (a : Fin k ↪ Fin N) (y : Fin k → X)
    (z : {i // i ∉ Set.range a} → X) :
    (splitParticles a).symm (y, z) ∘ a = y := by
  rw [← splitParticles_fst, MeasurableEquiv.apply_symm_apply]

theorem measurePreserving_splitParticles (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) :
    MeasurePreserving (splitParticles a) (Measure.pi fun _ => μ)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin N => μ) (splitLabels a)).symm

theorem measurePreserving_projection (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) :
    MeasurePreserving (fun x : Fin N → X => x ∘ a)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_fst.comp (measurePreserving_splitParticles μ a)

/-- Formula (7), with the observed labels given by a. -/
noncomputable def marginalDensity (μ : Measure X) (a : Fin k ↪ Fin N)
    (p : (Fin N → X) → ℝ) (y : Fin k → X) : ℝ :=
  ∫ z, p ((splitParticles a).symm (y, z)) ∂Measure.pi fun _ => μ

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem measurable_marginalDensity (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) (hp : Measurable p) : Measurable (marginalDensity μ a p) :=
  (hp.comp (splitParticles a).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem marginalDensity_congr (a : Fin k ↪ Fin N) (he : p =ᵐ[Measure.pi fun _ => μ] q) :
    marginalDensity μ a p =ᵐ[Measure.pi fun _ => μ] marginalDensity μ a q := by
  have hh := (measurePreserving_splitParticles μ a).symm.quasiMeasurePreserving.ae he
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with y hy
  exact integral_congr_ae hy

theorem marginalDensity_nonneg (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x) :
    ∀ᵐ y ∂Measure.pi (fun _ => μ), 0 ≤ marginalDensity μ a p y := by
  have hh := (measurePreserving_splitParticles μ a).symm.quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with y hy
  exact integral_nonneg_of_ae hy

theorem integral_marginalDensity (a : Fin k ↪ Fin N)
    (hi : Integrable p (Measure.pi fun _ => μ)) :
    (∫ y, marginalDensity μ a p y ∂Measure.pi fun _ => μ) =
      ∫ x, p x ∂Measure.pi fun _ => μ := by
  have he := (measurePreserving_splitParticles μ a).symm
  have hi' := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  exact (integral_prod _ hi').symm.trans (he.integral_comp' p)

theorem marginalDensity_mass (a : Fin k ↪ Fin N)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) :
    (∫ y, marginalDensity μ a p y ∂Measure.pi fun _ => μ) = 1 :=
  (integral_marginalDensity a (integrable_of_integral_eq_one hm)).trans hm

theorem marginalDensity_test (a : Fin k ↪ Fin N)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    {φ : (Fin k → X) → ℝ} (hφ : BoundedObservable φ) :
    (∫ y, marginalDensity μ a p y * φ y ∂Measure.pi fun _ => μ) =
      ∫ x, p x * φ (x ∘ a) ∂Measure.pi fun _ => μ := by
  have hi := (hφ.comp (measurePreserving_projection μ a).measurable).weighted
    (integrable_of_integral_eq_one hm)
  refine Eq.trans ?_ (integral_marginalDensity a hi)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [marginalDensity, splitParticles_symm, integral_mul_const]

end JabinWang
