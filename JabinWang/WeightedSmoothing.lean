import JabinWang.EntropyWeightedLimit
import JabinWang.SmoothedMoments
import JabinWang.TorusMeasure

/-!
# Exponential moments and the time-position marginals

An observable of one particle inherits a uniform exponential moment under
the unweighted product measure. Entropy then gives weighted L¹ convergence
before projection to the time-position marginal. This argument uses neither
symmetry of the density nor a boundedness assumption on the observable.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LpApproximation

variable {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [NormedAddCommGroup E]
  {μ ν : Measure Ω} {p : ℝ≥0∞}

/-- Any smaller measure preserves strong convergence and membership. -/
theorem mono_measure {g : ℕ → Ω → E} {f : Ω → E}
    (h : LpApproximation μ p g f) (hle : ν ≤ μ) : LpApproximation ν p g f :=
  ⟨fun n => (h.terms n).mono_measure hle, h.limit.mono_measure hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.converges
      (fun _ => zero_le _) (fun _ => eLpNorm_mono_measure _ hle)⟩

/-- For measurable fields, it suffices to check strong convergence after
pullback along the map defining the marginal. -/
theorem of_pullback {π : Ω → Y} {g : ℕ → Y → E} {f : Y → E}
    (hπ : Measurable π) (hg : ∀ n, AEStronglyMeasurable (g n) (μ.map π))
    (hf : AEStronglyMeasurable f (μ.map π))
    (h : LpApproximation μ p (fun n => g n ∘ π) (f ∘ π)) :
    LpApproximation (μ.map π) p g f := by
  refine ⟨fun n => (memLp_map_measure_iff (hg n) hπ.aemeasurable).mpr (h.terms n),
    (memLp_map_measure_iff hf hπ.aemeasurable).mpr h.limit, h.converges.congr' ?_⟩
  exact Eventually.of_forall fun n =>
    (eLpNorm_map_measure (p := p) ((hg n).sub hf) hπ.aemeasurable).symm

end LpApproximation

/-- A positive exponential tilt that is locally integrable on the cover. -/
def HasLocalExpMoment {d : ℕ} (f : ℝ × Cell d → ℝ) : Prop :=
  Measurable f ∧ ∃ c : ℝ, 0 < c ∧
    LocallyIntegrable (fun z => Real.exp (c * |f z|)) (cellTimeVolume d)

/-- Smooth approximation in the time-position law of an individual particle
from space-time entropy of the full density and one local exponential moment. -/
theorem smoothSeq_weighted {d N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
    {f : ℝ × Cell d → ℝ} (i : Fin N) (hf : LocallyIntegrable f (cellTimeVolume d))
    (hx : HasLocalExpMoment f) (hp : ∀ s x, 0 ≤ ρ s x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d)))) :
    LpApproximation ((particleLaw (Measure.pi fun _ : Fin N => torusVolume d) ρ t).map
      (timePosition i)) 1 (smoothSeq (cellTimeVolume d) f) f := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 t)
  let μ := Measure.pi (fun _ : Fin N => torusVolume d)
  let ν := m.prod (torusVolume d)
  have hπ : MeasurePreserving (timePosition i) (m.prod μ) ν :=
    (MeasurePreserving.id m).prod (measurePreserving_eval (fun _ : Fin N => torusVolume d) i)
  obtain ⟨hm, c, hc, hexp⟩ := hx
  obtain ⟨C, hC⟩ := smoothSeq_exp_bound (t := t) hc hm hf hexp
  have hg (n) := (smoothSeq_smooth hf n).continuous.measurable
  have hac : ν ≪ cellTimeVolume d :=
    (show m ≪ volume from Measure.absolutelyContinuous_restrict).prod
      (show torusVolume d ≪ volume from Measure.absolutelyContinuous_restrict)
  have hlim := hπ.quasiMeasurePreserving.tendsto_ae.eventually (hac.ae_le (smoothSeq_ae hf))
  refine LpApproximation.of_pullback hπ.measurable
    (fun n => (hg n).aestronglyMeasurable) hm.aestronglyMeasurable ?_
  refine entropy_weighted_limit (ρ := Function.uncurry ρ) (C := C)
    (ae_of_all _ fun z => hp z.1 z.2) hi he
    (fun n => ((hg n).comp hπ.measurable).aemeasurable) (hm.comp hπ.measurable).aemeasurable
    hlim hc (fun n => hπ.integrable_comp_of_integrable (hC n).1)
    (hπ.integrable_comp_of_integrable (integrable_cellTime hexp)) ?_
  intro n
  have h := hC n
  change Integrable _ ν ∧ (∫ z, Real.exp (c * |smoothSeq (cellTimeVolume d) f n z|) ∂ν) ≤ C at h
  rw [← hπ.map_eq] at h
  rw [integral_map hπ.aemeasurable h.1.aestronglyMeasurable] at h
  exact h.2

end JabinWang
