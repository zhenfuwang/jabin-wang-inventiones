import JabinWang.MarginalDensity
import JabinWang.InteractionTime
import JabinWang.TorusMeasure

/-!
# Time and label projections of the space-time law

Disintegrating against bounded tests gives the pushforward measures.
The resulting integral identities also hold for unbounded measurable
tests, with integrability transferred in both directions.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem preserving_of_observables {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : X → Y} (hp : Measurable p)
    (h : ∀ g, BoundedObservable g → (∫ x, g (p x) ∂μ) = ∫ y, g y ∂ν) :
    MeasurePreserving p μ ν := by
  refine ⟨hp, Measure.ext fun S hS => ?_⟩
  let g := S.indicator (fun _ => (1 : ℝ))
  have hg : BoundedObservable g :=
    ⟨measurable_const.indicator hS, 1, fun y => by by_cases hy : y ∈ S <;> simp [g, hy]⟩
  have he := (integral_map hp.aemeasurable hg.measurable.aestronglyMeasurable).trans (h g hg)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map p) S),
    ← ENNReal.ofReal_toReal (measure_ne_top ν S)]
  simpa [g, integral_indicator hS, measureReal_def] using congrArg ENNReal.ofReal he

variable {N k : ℕ} {ρ : ℝ → (Fin N → X) → ℝ} {s : ℝ} {μ : Measure X}
  [IsProbabilityMeasure μ]

noncomputable def marginalFlow (μ : Measure X) (a : Fin k ↪ Fin N)
    (ρ : ℝ → (Fin N → X) → ℝ) (u : ℝ) : (Fin k → X) → ℝ :=
  marginalDensity μ a (ρ u)

def projectLabels (a : Fin k ↪ Fin N) (z : ℝ × (Fin N → X)) : ℝ × (Fin k → X) :=
  (z.1, z.2 ∘ a)

theorem measurable_projectLabels (a : Fin k ↪ Fin N) :
    Measurable (projectLabels (X := X) a) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (a i)).comp measurable_snd)

theorem measurable_marginalFlow (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) (hm : Measurable (Function.uncurry ρ)) :
    Measurable (Function.uncurry (marginalFlow μ a ρ)) := by
  let f := fun z : (ℝ × (Fin k → X)) × ({i // i ∉ range a} → X) =>
    ρ z.1.1 ((splitParticles a).symm (z.1.2, z.2))
  have hf : Measurable f := hm.comp ((measurable_fst.comp measurable_fst).prodMk
    ((splitParticles a).symm.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem particleLaw_fst (hs : 0 ≤ s)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ u x, 0 ≤ ρ u x)
    (hn : ∀ u ∈ Icc 0 s, (∫ x, ρ u x ∂Measure.pi fun _ => μ) = 1) :
    MeasurePreserving Prod.fst (particleLaw (Measure.pi fun _ => μ) ρ s)
      (volume.restrict (Ioc 0 s)) := by
  haveI := particleLaw_finite hm hp hn
  refine preserving_of_observables measurable_fst fun g hg => ?_
  rw [(particleLaw_integral hs hm hp ((hg.comp measurable_fst).integrable _)).1,
    intervalIntegral.integral_of_le hs]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simp only [integral_mul_const, hn u (Ioc_subset_Icc_self hu), one_mul]

theorem particleLaw_projectLabels (hs : 0 ≤ s)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ u x, 0 ≤ ρ u x)
    (hn : ∀ u ∈ Icc 0 s, (∫ x, ρ u x ∂Measure.pi fun _ => μ) = 1) (a : Fin k ↪ Fin N) :
    MeasurePreserving (projectLabels a) (particleLaw (Measure.pi fun _ => μ) ρ s)
      (particleLaw (Measure.pi fun _ => μ) (marginalFlow μ a ρ) s) := by
  have hm' := measurable_marginalFlow μ a hm
  have hp' (u y) : 0 ≤ marginalFlow μ a ρ u y := integral_nonneg fun z => hp u _
  haveI := particleLaw_finite hm hp hn
  haveI := particleLaw_finite hm' hp' (fun u hu => marginalDensity_mass a (hn u hu))
  refine preserving_of_observables (measurable_projectLabels a) fun g hg => ?_
  rw [(particleLaw_integral hs hm hp ((hg.comp (measurable_projectLabels a)).integrable _)).1,
    (particleLaw_integral hs hm' hp' (hg.integrable _)).1]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs]
  intro u hu
  exact (marginalDensity_test a (hn u hu) (hg.comp (measurable_const.prodMk measurable_id))).symm

end JabinWang
