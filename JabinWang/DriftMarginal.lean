import JabinWang.DriftEnvelope

/-!
# Drift estimates under a time-position marginal

The spatial envelope is integrable under each marginal up to almost every
endpoint. This gives both the drift pairing and the envelope required
for the time average of the transport term.
-/

namespace JabinWang
open MeasureTheory Set

/-- Restriction to a shorter interval preserves integrability. -/
theorem integrable_shrink_time {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {f : ℝ × X → ℝ} {s t : ℝ}
    (hi : Integrable f ((volume.restrict (Ioc 0 t)).prod ν)) (hs : s ≤ t) :
    Integrable f ((volume.restrict (Ioc 0 s)).prod ν) := by
  apply hi.mono_measure
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono (Set.prod_mono (Ioc_subset_Ioc_right hs) (Subset.refl _)) le_rfl

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {R : ReferenceEquation (Cell d) E} {t : ℝ} {b : Cell d → ℝ}

/-- Both terms used in the two-stage gradient approximation are integrable
under the same particle marginal at each good endpoint. -/
theorem DriftEnvelope.marginals (h : DriftEnvelope ρ R t b)
    (hd : StronglyMeasurable (Function.uncurry R.drift)) (G c : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      let μ := (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)
      Integrable (Function.uncurry R.drift) μ ∧
        Integrable (fun z => (∑ _ : Fin d, b z.2 * G) / c) μ := by
  have hb : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
      ‖R.drift z.1 z.2‖ ≤ b z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h.bound).mono fun z hz => hz z.2
  filter_upwards [h.particle, ae_restrict_mem measurableSet_Icc] with s hi hs
  have he := particleLaw_ae_timePosition ρ hs hb
  intro i
  have hm : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hbi : Integrable (fun z => b z.2)
      ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)) :=
    (integrable_map_measure (h.measurable.comp measurable_snd).aestronglyMeasurable
      hm.aemeasurable).mpr (hi i)
  refine ⟨(integrable_map_measure hd.aestronglyMeasurable hm.aemeasurable).mpr ?_,
    (integrable_finset_sum Finset.univ (fun _ _ => hbi.mul_const G)).div_const c⟩
  exact (hi i).mono' (hd.comp_measurable hm).aestronglyMeasurable (he.mono fun _ hz => hz i)

end JabinWang
