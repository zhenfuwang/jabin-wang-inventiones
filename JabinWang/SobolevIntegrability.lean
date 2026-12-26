import JabinWang.SobolevData

/-!
# Local integrability from essential slice bounds

The periodic extension of a field with uniformly bounded spatial L¹ norm
at almost every time is locally integrable on the slab. Applied to each
Hessian component, this gives an integrable majorant for the time source.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {M T : ℝ}

/-- A measurable cutoff discards all exceptional slices before the
periodic covering argument. On the slab this preserves the field almost
everywhere, including when its given values outside the slab are arbitrary. -/
theorem locallyIntegrable_of_slices {r : ℝ → Cell d → ℝ}
    (hm : Measurable (Function.uncurry r)) (hM : 0 ≤ M)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∀ b : Fin d → ℤ, Function.Periodic (r s) (fun j => (b j : ℝ))) ∧
      Integrable (r s) (torusVolume d) ∧ (∫ x, ‖r s x‖ ∂torusVolume d) ≤ M) :
    LocallyIntegrable (Function.uncurry r) ((volume.restrict (Icc 0 T)).prod volume) := by
  classical
  obtain ⟨S, hS, ha, hs⟩ := goodTimes h
  let u := fun z : ℝ × Cell d => if z.1 ∈ S then r z.1 z.2 else 0
  have hu : Measurable u := Measurable.ite (hS.preimage measurable_fst) hm measurable_const
  have hp : SpacePeriodic u := by
    intro b z
    simp only [u, Prod.fst_add, Prod.snd_add, add_zero]
    by_cases hz : z.1 ∈ S
    · rw [if_pos hz, if_pos hz]
      exact (hs z.1 hz).1 b z.2
    · rw [if_neg hz, if_neg hz]
  have hi (s) : Integrable (fun x => u (s, x)) (torusVolume d) ∧
      (∫ x, ‖u (s, x)‖ ∂torusVolume d) ≤ M := by
    by_cases h' : s ∈ S
    · simpa only [u, if_pos h'] using (hs s h').2
    · simp [u, h', hM]
  have hloc : LocallyIntegrable u (cellTimeVolume d) := by
    apply hp.locallyIntegrable
    intro a b
    have hm' : AEStronglyMeasurable u ((volume.restrict (Icc a b)).prod (torusVolume d)) :=
      hu.aestronglyMeasurable
    refine (integrable_prod_iff hm').mpr ⟨ae_of_all _ fun s => (hi s).1, ?_⟩
    refine (integrable_const M).mono' hm'.norm.integral_prod_right' (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hi s).2
  let μ := (volume.restrict (Icc 0 T)).prod (volume : Measure (Cell d))
  have hle : μ ≤ cellTimeVolume d := by
    unfold μ cellTimeVolume
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hae : ∀ᵐ z ∂μ, z.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae ha
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  refine (Integrable.mono_measure (hloc.integrableOn_isCompact hK)
    (Measure.restrict_mono (Subset.refl K) hle)).congr ?_
  filter_upwards [ae_restrict_of_ae hae] with z hz
  exact if_pos hz

private theorem hessian_sum {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {u : ι → X → ℝ}
    (hi : ∀ k, LocallyIntegrable (u k) μ) :
    LocallyIntegrable (fun z => ∑ k, |u k z|) μ := by
  refine locallyIntegrable_finset_sum (μ := μ) (f := fun k z => |u k z|) Finset.univ ?_
  intro k _ z
  simpa only [Real.norm_eq_abs] using (hi k z).norm

/-- An affine bound by the Hessian suffices for local integrability of
the time derivative. The derivative itself need not be periodic. -/
theorem locallyIntegrable_of_timeGrowth {E : Type*} {R : ReferenceEquation (Cell d) E}
    {P : ℝ → InteractionFields (Cell d) d} {L B : ℝ}
    (hm : Measurable (Function.uncurry R.dt))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hper : ∀ s ∈ Icc 0 T, ∀ k, ∀ b : Fin d → ℤ,
      Function.Periodic ((P s).hess k) (fun j => (b j : ℝ)))
    (hM : 0 ≤ M) (hH : ∀ᵐ s ∂volume.restrict (Icc 0 T), HessianL1 (P s) M)
    (hb : TimeGrowth R P T L B) :
    LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 T)).prod volume) := by
  let μ := (volume.restrict (Icc 0 T)).prod (volume : Measure (Cell d))
  let H := fun z : ℝ × Cell d => ∑ k, |(P z.1).hess k z.2|
  have hi (k) : LocallyIntegrable (fun z : ℝ × Cell d => (P z.1).hess k z.2) μ := by
    apply locallyIntegrable_of_slices (r := fun s => (P s).hess k) (hh k) hM
    filter_upwards [ae_restrict_mem measurableSet_Icc, hH] with s hs h
    exact ⟨hper s hs k, h k⟩
  have hsum : LocallyIntegrable H μ :=
    hessian_sum (u := fun k (z : ℝ × Cell d) => (P z.1).hess k z.2) hi
  have hmeas : Measurable H :=
    Finset.measurable_sum _ fun k _ => continuous_abs.measurable.comp (hh k)
  have hle : ∀ᵐ z ∂μ, |R.dt z.1 z.2| ≤ L * H z + B := by
    have hs : MeasurableSet {z | |R.dt z.1 z.2| ≤ L * H z + B} :=
      measurableSet_le (continuous_abs.measurable.comp hm)
        ((measurable_const.mul hmeas).add measurable_const)
    exact (Measure.ae_prod_iff_ae_ae (p := fun z => |R.dt z.1 z.2| ≤ L * H z + B) hs).mpr hb
  refine ((hsum.smul L).add (locallyIntegrable_const B)).mono hm.aestronglyMeasurable ?_
  filter_upwards [hle] with z hz
  exact (show ‖R.dt z.1 z.2‖ ≤ L * H z + B by rwa [Real.norm_eq_abs]).trans
    (Real.le_norm_self _)

end JabinWang
