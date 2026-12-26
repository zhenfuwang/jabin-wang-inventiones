import JabinWang.SingularEntropySolution
import JabinWang.RegularCurrent

/-!
# The particle measure at a fixed time

The measure used for a configuration drift is obtained by inserting the
time into the spatial law. Fubini transfers integrability under the full
space-time law to almost every such slice. For estimates available only
up to almost every endpoint, a countable family of shorter intervals
suffices to cover the open time interval.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s t : ℝ}

/-- The spatial particle law with the time coordinate fixed to `s`. -/
noncomputable def particleSlice (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) :
    Measure (ℝ × (Fin N → Cell d)) :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  (m.withDensity (fun x => ENNReal.ofReal (ρ s x))).map (Prod.mk s)

theorem particleSlice_time (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) :
    ∀ᵐ z ∂particleSlice ρ s, z.1 = s :=
  (measurableEmbedding_prodMk_left s).ae_map_iff.mpr (ae_of_all _ fun _ => rfl)

theorem particleSlice_cell (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) :
    ∀ᵐ z ∂particleSlice ρ s, ∀ i, z.2 i ∈ Icc (0 : Cell d) 1 := by
  apply (measurableEmbedding_prodMk_left s).ae_map_iff.mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hcell : ∀ᵐ x ∂torusVolume d, x ∈ Icc (0 : Cell d) 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact ⟨fun j => (hx j (mem_univ _)).1, fun j => (hx j (mem_univ _)).2.le⟩
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hcell

theorem particleSlice_probability (hp : ∀ x, 0 ≤ ρ s x)
    (hmass : (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    IsProbabilityMeasure (particleSlice ρ s) := by
  constructor
  unfold particleSlice
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hmass)
      (ae_of_all _ hp), hmass, ENNReal.ofReal_one]

theorem particleSlice_finite (hp : ∀ x, 0 ≤ ρ s x)
    (hmass : (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    IsFiniteMeasure (particleSlice ρ s) := by
  haveI := particleSlice_probability hp hmass
  infer_instance

/-- Any almost-everywhere statement about the space-time law persists
on almost every slice. The predicate itself need not be measurable. -/
theorem ae_particleSlice (hm : Measurable (Function.uncurry ρ))
    {P : ℝ × (Fin N → Cell d) → Prop}
    (h : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ t, P z) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ z ∂particleSlice ρ s, P z := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hf := (ae_withDensity_iff hm.ennreal_ofReal).mp h
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with s hs
  exact (measurableEmbedding_prodMk_left s).ae_map_iff.mpr
    ((ae_withDensity_iff hm.of_uncurry_left.ennreal_ofReal).mpr hs)

private theorem real_integrable_particleSlice (hm : Measurable (Function.uncurry ρ))
    {f : ℝ × (Fin N → Cell d) → ℝ}
    (hi : Integrable f (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable f (particleSlice ρ s) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have h := (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  filter_upwards [h.prod_right_ae] with s hs
  apply (measurableEmbedding_prodMk_left s).integrable_map_iff.mpr
  exact (integrable_withDensity_iff_integrable_smul' hm.of_uncurry_left.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hs

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ × (Fin N → Cell d) → E} {p : ℝ≥0∞}

/-- Every positive finite exponent transfers to the fixed-time laws. -/
theorem memLp_particleSlice (hm : Measurable (Function.uncurry ρ)) (hp₀ : p ≠ 0) (hpt : p ≠ ∞)
    (hi : MemLp f p (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), MemLp f p (particleSlice ρ s) := by
  obtain ⟨g, hg, he⟩ := hi.aestronglyMeasurable
  filter_upwards [ae_particleSlice hm he,
    real_integrable_particleSlice hm (hi.integrable_norm_rpow hp₀ hpt)] with s hs hsi
  have hsg : f =ᵐ[particleSlice ρ s] g := hs
  exact (integrable_norm_rpow_iff (hg.aestronglyMeasurable.congr hsg.symm) hp₀ hpt).mp hsi

theorem integrable_particleSlice (hm : Measurable (Function.uncurry ρ))
    (hi : Integrable f (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable f (particleSlice ρ s) := by
  simpa only [memLp_one_iff_integrable] using memLp_particleSlice hm one_ne_zero
    ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hi)

/-- A property holding on almost every initial subinterval holds
almost everywhere up to the final time. A rational number strictly
between the sample time and the endpoint selects a good subinterval. -/
theorem ae_of_ae_prefixes {P : ℝ → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ q ∂volume.restrict (Icc 0 s), P q) :
    ∀ᵐ q ∂volume.restrict (Icc 0 t), P q := by
  have hr (u : ℚ) : ∀ᵐ q ∂(volume : Measure ℝ), q ∈ Icc 0 (u : ℝ) → (u : ℝ) < t → P q := by
    by_cases hu : 0 ≤ (u : ℝ) ∧ (u : ℝ) < t
    · obtain ⟨s, hs, hus⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict h)).exists_mem_open
        isOpen_Ioo (nonempty_Ioo.mpr hu.2)
      have hs' := hs (show s ∈ Icc 0 t from ⟨hu.1.trans hus.1.le, hus.2.le⟩)
      filter_upwards [ae_imp_of_ae_restrict hs'] with q hq
      exact fun hqu _ => hq (Icc_subset_Icc_right hus.1.le hqu)
    · exact ae_of_all _ fun _ hq hut => (hu ⟨hq.1.trans hq.2, hut⟩).elim
  rw [← restrict_Ico_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae (ae_all_iff.mpr hr)]
    with q hq hq'
  obtain ⟨u, hqu, hut⟩ := exists_rat_btwn hq.2
  exact hq' u ⟨hq.1, hqu.le⟩ hut

/-- The space-time norm may be finite only up to almost every endpoint. -/
theorem memLp_particleSlice_of_ae (hm : Measurable (Function.uncurry ρ))
    (hp₀ : p ≠ 0) (hpt : p ≠ ∞)
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      MemLp f p (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), MemLp f p (particleSlice ρ s) :=
  ae_of_ae_prefixes (hi.mono fun _ hs => memLp_particleSlice hm hp₀ hpt hs)

theorem integrable_particleSlice_of_ae (hm : Measurable (Function.uncurry ρ))
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable f (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable f (particleSlice ρ s) :=
  ae_of_ae_prefixes (hi.mono fun _ hs => integrable_particleSlice hm hs)

variable [InnerProductSpace ℝ E] {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {F : Cell d → E}

/-- The Fisher bound gives a square-integrable density score at almost
every time, simultaneously for all particles. -/
theorem densityScore_particleSlice (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hgradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, MemLp (densityScore ρ w i) 2 (particleSlice ρ s) :=
  ae_all_iff.mpr fun i => memLp_particleSlice_of_ae hm two_ne_zero ENNReal.ofNat_ne_top
    (hgradient.mono fun _ hs => (hs.score hm hp).1 i)

/-- The tested external field has integrable slices under the same
particle law as the score. -/
theorem external_particleSlice (hm : Measurable (Function.uncurry ρ))
    (hF : StronglyMeasurable F) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (htest : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      ExternalTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (fun z => z.2 i) F e) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      Integrable (fun z => F (z.2 i)) (particleSlice ρ s) := by
  refine ae_all_iff.mpr fun i => integrable_particleSlice_of_ae hm ?_
  have hπ : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  filter_upwards [htest] with s hs
  exact (integrable_norm_iff (hF.comp_measurable hπ).aestronglyMeasurable).mp
    ((hs i).integrable_norm hπ hF hn)

end JabinWang
