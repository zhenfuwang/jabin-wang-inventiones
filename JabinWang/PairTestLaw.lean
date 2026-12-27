import JabinWang.LawProjection
import JabinWang.JointProjection

/-!
# Pulling the test bounds back to the full particle law

The time envelope keeps its L² bound because every spatial slice
has mass one. The pointwise bounds are required only almost everywhere
for the base measure on each pair of observed positions.
-/

namespace JabinWang
open MeasureTheory Set

theorem integral_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {g : Y → ℝ} (hg : Measurable g) :
    (∫ x, g (p x) ∂μ) = ∫ y, g y ∂ν :=
  (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
  {M : ℝ → ℝ} {t s : ℝ}

def pairPull (a : Fin 2 ↪ Fin N) (φ : ℝ → (Fin 2 → Cell d) → ℝ)
    (z : ℝ × (Fin N → Cell d)) : ℝ := φ z.1 (z.2 ∘ a)

theorem measurable_pairPull (a : Fin 2 ↪ Fin N) (h : Measurable (Function.uncurry φ)) :
    Measurable (pairPull a φ) :=
  h.comp (measurable_projectLabels a)

private theorem integrable_time_envelope {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : X → ℝ} {s t : ℝ} {M : ℝ → ℝ}
    (htime : MeasurePreserving p μ (volume.restrict (Ioc 0 s)))
    (hs : s ≤ t) (hm : Measurable M)
    (hi : Integrable (fun u => M u ^ 2) (volume.restrict (Ioc 0 t)))
    (hu : (∫ u in Ioc 0 t, M u ^ 2) ≤ 1) :
    Integrable (fun z => M (p z) ^ 2) μ ∧ (∫ z, M (p z) ^ 2 ∂μ) ≤ 1 := by
  have hle : volume.restrict (Ioc 0 s) ≤ volume.restrict (Ioc 0 t) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl
  refine ⟨htime.integrable_comp_of_integrable (hi.mono_measure hle), ?_⟩
  have hM : Measurable (fun u => M u ^ 2) := hm.pow_const (2 : ℕ)
  have he := integral_preserving htime hM
  exact he.trans_le ((integral_mono_measure (f := fun u => M u ^ 2) hle
    (ae_of_all _ fun u => sq_nonneg (M u)) hi).trans hu)

theorem PairSobolev.time_bound (h : PairSobolev φ D M t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ u x, 0 ≤ ρ u x)
    (hn : ∀ u ∈ Icc 0 t, (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hs : s ∈ Icc 0 t) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    Integrable (fun z => M z.1 ^ 2) μ ∧ (∫ z, M z.1 ^ 2 ∂μ) ≤ 1 := by
  intro μ
  have htime : MeasurePreserving Prod.fst μ (volume.restrict (Ioc 0 s)) :=
    particleLaw_fst (μ := torusVolume d) (ρ := ρ) hs.1 hm hp
      (fun u hu => hn u (Icc_subset_Icc_right hs.2 hu))
  exact integrable_time_envelope htime hs.2 h.envelope h.square h.unit

theorem PairSobolev.bounds (h : PairSobolev φ D M t)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (hs : s ≤ t) (a : Fin 2 ↪ Fin N) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s,
      |pairPull a φ z| ≤ M z.1 ∧ ∑ j, pairPull a (D j) z ^ 2 ≤ M z.1 ^ 2 := by
  have hm : Measurable (fun z : ℝ × (Fin N → Cell d) => M z.1) :=
    h.envelope.comp measurable_fst
  have hD := Finset.measurable_sum Finset.univ fun j _ =>
    (measurable_pairPull a (h.gradient j)).pow_const 2
  apply (withDensity_absolutelyContinuous _ _).ae_le
  refine (Measure.ae_prod_iff_ae_ae
    ((measurableSet_le (continuous_abs.measurable.comp (measurable_pairPull a h.measurable)) hm).inter
      (measurableSet_le hD (hm.pow_const 2)))).mpr ?_
  refine ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs)) ?_
  filter_upwards [h.slice] with u hu
  exact (measurePreserving_projection (torusVolume d) a).quasiMeasurePreserving.ae
    ((joint_volume_ac 2 d).ae_le hu.bound)

end JabinWang
