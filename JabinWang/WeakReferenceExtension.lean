import JabinWang.ReflectedFields
import JabinWang.ReflectedIntegrability
import JabinWang.ReferenceTimeEquation

/-!
# Weak extension with an integrable time derivative

Extension across the time endpoints is independent of the exponential
moments used by the entropy argument. Here a uniform spatial L¹ bound on
each Hessian entry suffices. No estimate of the transport term is used.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {E : Type*} {t a G M : ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

/-- A bound in space on each entry, with no information at exceptional times. -/
def HessianL1 (D : InteractionFields (Cell d) d) (M : ℝ) : Prop :=
  ∀ k, Integrable (D.hess k) (torusVolume d) ∧
    (∫ x, ‖D.hess k x‖ ∂torusVolume d) ≤ M

private theorem integrable_reflected_hessian (h : ReferenceSlab r P R t)
    (ha : a ∈ Ioo 0 t) (ha' : HessianL1 (P a) M)
    (hH : ∀ᵐ s ∂volume.restrict (Icc 0 t), HessianL1 (P s) M) (k : Fin (d * d)) :
    LocallyIntegrable (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2)
      (cellTimeVolume d) := by
  let H := fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2
  have hm : Measurable H := (h.hess k).comp
    (((continuous_reflectedTime ha).measurable.comp measurable_fst).prodMk measurable_snd)
  have hp : SpacePeriodic H := by
    intro b z
    simp only [H, Prod.fst_add, Prod.snd_add, add_zero]
    exact h.hess_periodic _ (reflectedTime_mem ha z.1) k b z.2
  have hh := ae_reflectedTime (P := fun s => HessianL1 (P s) M) ha ha' hH
  apply hp.locallyIntegrable
  intro l u
  have hmeas : AEStronglyMeasurable H ((volume.restrict (Icc l u)).prod (torusVolume d)) :=
    hm.aestronglyMeasurable
  refine (integrable_prod_iff hmeas).mpr ⟨ae_restrict_of_ae (hh.mono fun _ hs => (hs k).1), ?_⟩
  refine (integrable_const M).mono' hmeas.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_of_ae hh] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hs k).2

/-- A weak extension with the original traces. Every value of the extended
density comes from the slab, so positivity and mass bounds are preserved. -/
theorem ReferenceSlab.extendWeak (h : ReferenceSlab r P R t) (ht : 0 < t)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hH : ∀ᵐ s ∂volume.restrict (Icc 0 t), HessianL1 (P s) M)
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (htime : ReferenceTimeEquation r R.dt t) :
    ∃ a ∈ Ioo 0 t,
      PeriodicDerivatives (Function.uncurry (r ∘ reflectedTime t a))
        (Function.uncurry (reflectEquation R t a).dt)
        (fun j z => (P (reflectedTime t a z.1)).grad j z.2)
        (fun k z => (P (reflectedTime t a z.1)).hess k z.2) ∧
      EqOn (reflectedTime t a) id (Icc 0 t) ∧
      EqOn (reflectEquation R t a).dt R.dt (Icc 0 t) ∧
      ∀ s, reflectedTime t a s ∈ Icc 0 t := by
  obtain ⟨a, hgood, ha⟩ := (Measure.dense_of_ae
    (ae_imp_of_ae_restrict (h.spatial.and hH))).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht)
  obtain ⟨hsp, hHa⟩ := hgood (Ioo_subset_Icc_self ha)
  have hpaths := (htime.balance ht h.continuous h.bounded hi).paths ht h.continuous h.bounded hi
  exact ⟨a, ha, h.reflectedDerivatives ha hsp hg (locallyIntegrable_reflectedSign ha hi)
    (integrable_reflected_hessian h ha hHa hH) hpaths,
    fun s hs => reflectedTime_eq hs a, reflectEquation_eq ha, reflectedTime_mem ha⟩

end JabinWang
