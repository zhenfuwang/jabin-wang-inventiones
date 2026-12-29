import JabinWang.JFA.Empirical

/-!
# Distribution of an ordered selection of particles

The one-particle volume may be infinite. Splitting the coordinates
before applying Fubini avoids normalizing that volume.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section


variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
  {N k : ℕ} {p : (Fin N → Z) → ℝ}

theorem selection_mass (a : Fin k ↪ Fin N) (hi : Integrable p (iid m N)) :
    (∫ y, marginalDensity m a p y ∂iid m k) = ∫ z, p z ∂iid m N := by
  have he := (split_preserving m a).symm
  have hi' := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  exact (integral_prod _ hi').symm.trans (he.integral_comp' p)

theorem Density.marginal (hp : Density (iid m N) p) (a : Fin k ↪ Fin N) :
    Density (iid m k) (marginalDensity m a p) where
  measurable :=
    (hp.measurable.comp (splitParticles a).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
  nonneg _ := integral_nonneg fun _ => hp.nonneg _
  mass := (selection_mass a hp.integrable).trans hp.mass

theorem Density.selection (hp : Density (iid m N) p) (a : Fin k ↪ Fin N)
    {φ : (Fin k → Z) → ℝ} (hφ : BoundedObservable φ) :
    (∫ z, φ (z ∘ a) ∂lawOfDensity (iid m N) p) =
      ∫ y, φ y ∂lawOfDensity (iid m k) (marginalDensity m a p) := by
  have hi := (hφ.projection a).weighted hp.integrable
  rw [hp.integral,(hp.marginal a).integral,← selection_mass a hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [marginalDensity, splitParticles_symm, integral_mul_const]

theorem Density.map_selection (hp : Density (iid m N) p) (a : Fin k ↪ Fin N) :
    MeasurePreserving (fun z : Fin N → Z => z ∘ a) (lawOfDensity (iid m N) p)
      (lawOfDensity (iid m k) (marginalDensity m a p)) := by
  have hm : Measurable (fun z : Fin N → Z => z ∘ a) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (a i)
  haveI := hp.probability
  haveI := (hp.marginal a).probability
  refine ⟨hm,?_⟩
  ext s hs
  let φ := s.indicator (fun _ => (1:ℝ))
  have hφ : BoundedObservable φ := by
    refine ⟨measurable_const.indicator hs,1,fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [φ,hz]
  have h := hp.selection a hφ
  rw [← integral_map hm.aemeasurable hφ.measurable.aestronglyMeasurable] at h
  simp only [φ, integral_indicator_const _ hs, smul_eq_mul, mul_one, measureReal_def] at h
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp h


end
end JabinWang.JFA
