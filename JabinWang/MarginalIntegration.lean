import JabinWang.LawProjection
import JabinWang.FisherBarycenter

/-!
# Integrating unobserved coordinates with a time parameter

The same change of variables works for scalar densities, vector
gradients and their nonlinear energy densities. The measure here is
the unweighted product of time and configuration volume.
-/

namespace JabinWang
open MeasureTheory Set

variable {N k : ℕ} {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable abbrev configurationMeasure (μ : Measure X) (N : ℕ) (t : ℝ) :=
  (volume.restrict (Ioc 0 t)).prod (Measure.pi fun _ : Fin N => μ)

abbrev RemainingLabels (a : Fin k ↪ Fin N) := {i // i ∉ range a}

noncomputable def joinLabels (a : Fin k ↪ Fin N) :
    ((ℝ × (Fin k → X)) × (RemainingLabels a → X)) ≃ᵐ (ℝ × (Fin N → X)) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl ℝ).prodCongr (splitParticles a).symm)

theorem project_joinLabels (a : Fin k ↪ Fin N) (z : ℝ × (Fin k → X)) (y : RemainingLabels a → X) :
    projectLabels a (joinLabels a (z, y)) = z :=
  Prod.ext rfl (splitParticles_symm a z.2 y)

noncomputable def averageLabels (μ : Measure X) (a : Fin k ↪ Fin N)
    (u : ℝ × (Fin N → X) → E) (z : ℝ × (Fin k → X)) : E :=
  ∫ y, u (joinLabels a (z, y)) ∂Measure.pi fun _ => μ

theorem averageLabels_density (μ : Measure X) (a : Fin k ↪ Fin N)
    (ρ : ℝ → (Fin N → X) → ℝ) :
    averageLabels μ a (Function.uncurry ρ) = Function.uncurry (marginalFlow μ a ρ) := rfl

variable {μ : Measure X} [IsProbabilityMeasure μ] {t : ℝ} {u v : ℝ × (Fin N → X) → E}

theorem measurePreserving_joinLabels (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) (t : ℝ) :
    MeasurePreserving (joinLabels a)
      ((configurationMeasure μ k t).prod (Measure.pi fun _ => μ)) (configurationMeasure μ N t) :=
  ((MeasurePreserving.id (volume.restrict (Ioc 0 t))).prod
    (measurePreserving_splitParticles μ a).symm).comp (measurePreserving_prodAssoc _ _ _)

theorem ae_joinLabels (a : Fin k ↪ Fin N) {P : ℝ × (Fin N → X) → Prop}
    (h : ∀ᵐ z ∂configurationMeasure μ N t, P z) :
    ∀ᵐ z ∂configurationMeasure μ k t, ∀ᵐ y ∂Measure.pi (fun _ => μ), P (joinLabels a (z, y)) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_joinLabels μ a t).quasiMeasurePreserving.ae h)

omit [NormedSpace ℝ E] in
theorem integrable_joinLabels (a : Fin k ↪ Fin N) (h : Integrable u (configurationMeasure μ N t)) :
    Integrable (fun z => u (joinLabels a z))
      ((configurationMeasure μ k t).prod (Measure.pi fun _ => μ)) :=
  ((measurePreserving_joinLabels μ a t).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr h

theorem integrable_averageLabels (a : Fin k ↪ Fin N) (h : Integrable u (configurationMeasure μ N t)) :
    Integrable (averageLabels μ a u) (configurationMeasure μ k t) :=
  (integrable_joinLabels a h).integral_prod_left

theorem integral_averageLabels (a : Fin k ↪ Fin N) (h : Integrable u (configurationMeasure μ N t)) :
    (∫ z, averageLabels μ a u z ∂configurationMeasure μ k t) =
      ∫ z, u z ∂configurationMeasure μ N t :=
  (integral_prod _ (integrable_joinLabels a h)).symm.trans
    ((measurePreserving_joinLabels μ a t).integral_comp' u)

theorem averageLabels_congr (a : Fin k ↪ Fin N) (he : u =ᵐ[configurationMeasure μ N t] v) :
    averageLabels μ a u =ᵐ[configurationMeasure μ k t] averageLabels μ a v := by
  filter_upwards [ae_joinLabels a he] with z hz
  exact integral_congr_ae hz

end JabinWang
