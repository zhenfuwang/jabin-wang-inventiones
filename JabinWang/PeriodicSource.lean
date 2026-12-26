import JabinWang.SobolevIntegrability

/-!
# Periodic extension of a space-time integrable source

Restrict the source to a measurable set of periodic slices in the time
slab and extend by zero at the remaining times. The integral over the
cell then controls local integrability on the cover without requiring a
uniform spatial bound on individual slices.
-/

namespace JabinWang
open MeasureTheory Set

/-- An integrable source on the time slab and the unit cell extends
locally in space whenever almost every time slice is periodic. -/
theorem locallyIntegrable_of_cell_product {d : ℕ} {t : ℝ} {g : ℝ → Cell d → ℝ}
    (hm : Measurable (Function.uncurry g))
    (hp : ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ b : Fin d → ℤ,
      Function.Periodic (g q) (fun j => (b j : ℝ)))
    (hi : Integrable (Function.uncurry g) ((volume.restrict (Icc 0 t)).prod (torusVolume d))) :
    LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 t)).prod volume) := by
  classical
  obtain ⟨S, hS, ha, hs⟩ := goodTimes (hp.and (ae_restrict_mem measurableSet_Icc))
  let A := S ×ˢ (univ : Set (Cell d))
  let u := A.indicator (Function.uncurry g)
  have hu : SpacePeriodic u := by
    intro b z
    by_cases hz : z.1 ∈ S
    · have hz' : z + (0, fun j => (b j : ℝ)) ∈ A := by
        exact ⟨by simpa only [Prod.fst_add, add_zero] using hz, mem_univ _⟩
      rw [show u = A.indicator (Function.uncurry g) from rfl, indicator_of_mem hz',
        indicator_of_mem (show z ∈ A from ⟨hz, mem_univ _⟩)]
      simpa only [Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero] using (hs z.1 hz).1 b z.2
    · simp [u, A, hz]
  have hi' : Integrable u ((volume : Measure ℝ).prod (torusVolume d)) := by
    rw [Measure.restrict_prod_eq_prod_univ] at hi
    have hsub : A ⊆ Icc 0 t ×ˢ univ :=
      prod_mono (fun q hq => (hs q hq).2) (Subset.refl _)
    exact (IntegrableOn.mono_set hi hsub).integrable_indicator (hS.prod MeasurableSet.univ)
  have hloc : LocallyIntegrable u (cellTimeVolume d) := by
    apply hu.locallyIntegrable
    intro a b
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi'.mono_measure Measure.restrict_le_self
  let μ := (volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d))
  have hle : μ ≤ cellTimeVolume d := by
    unfold μ cellTimeVolume
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hae : ∀ᵐ z ∂μ, z.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae ha
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  refine (Integrable.mono_measure (hloc.integrableOn_isCompact hK)
    (Measure.restrict_mono (Subset.refl K) hle)).mono hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae hae] with z hz
  exact le_of_eq (congrArg norm (indicator_of_mem (show z ∈ A from ⟨hz, mem_univ _⟩) _).symm)

end JabinWang
