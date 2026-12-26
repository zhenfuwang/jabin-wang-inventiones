import JabinWang.MarginalPower
import JabinWang.ShiftSquare
import JabinWang.RelativeTime

/-!
# Finite cell powers on particle marginals

A uniform spatial L^(2(d+1)) bound and an integrable particle score give
a uniform second moment for every space-time translate. The score is
always evaluated at the time of the particle law.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cell d} {u : Fin d → Ω → ℝ} {M : ℝ} {g : Cell d → ℝ}

theorem SpatialScore.shift (hs : SpatialScore μ X u) (y : Cell d) :
    SpatialScore μ (fun z => X z + y) u := by
  intro j f hf
  simpa only [cellPartial_shift] using hs j _ (hf.shift y)

theorem SpatialScore.shiftSquare [IsProbabilityMeasure μ] (hs : SpatialScore μ X u)
    (hx : Measurable X) (hac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z))
    (hi : ∀ j, Integrable (u j) μ) (hg : CellLp (fun x => g x ^ 2) M) :
    ShiftSquare μ X g (sobolevAverageConstant d M + marginalCost d M * scoreVariation μ u) :=
  fun y => (hs.shift y).marginal_bound (hx.add_const y)
    (fun h => hac ((measurePreserving_add_right volume y).quasiMeasurePreserving.ae h)) hi
    (ENNReal.toReal_nonneg.trans hg.bound) hg.measurable hg.periodic
    (fun _ => sq_nonneg _) hg.power.1 hg.power.2

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}

theorem particleSlice_spatial_ae (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ)
    (i : Fin N) {p : Cell d → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂particleSlice ρ s, p (z.2 i) := by
  apply (measurableEmbedding_prodMk_left s).ae_map_iff.mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
    (ae_restrict_of_ae h)

private theorem slice_integrable (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x) {f : ℝ × (Fin N → Cell d) → ℝ}
    (hf : Integrable f (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    Integrable (fun s => ∫ z, f z ∂particleSlice ρ s) (volume.restrict (Ioc 0 t)) := by
  simp_rw [integral_particleSlice hm.of_uncurry_left (hp _)]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (particleLaw_integral ht hm hp hf).2

private theorem square_of_slices (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    {B : ℝ → ℝ} (hB : Integrable B (volume.restrict (Ioc 0 t)))
    {f : ℝ × (Fin N → Cell d) → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), SquareBound (particleSlice ρ s) f (B s)) :
    SquareBound (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) f
      (∫ s in Ioc 0 t, B s) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI : IsFiniteMeasure (particleLaw m ρ t) := particleLaw_finite hm hp hmass
  let F (n : ℕ) z := min (f z ^ 2) (n : ℝ)
  have hF (n : ℕ) : Measurable (F n) := (hf.pow_const 2).min measurable_const
  have hn (n z) : 0 ≤ F n z := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hi (n) (ν : Measure (ℝ × (Fin N → Cell d))) [IsFiniteMeasure ν] : Integrable (F n) ν :=
    Integrable.of_bound (hF n).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hn n z)]; exact min_le_right _ _)
  refine fatou_bound (fun n => hi n (particleLaw m ρ t)) (fun n => ae_of_all _ (hn n))
    (hf.pow_const 2) (ae_of_all _ fun z => ?_) (fun n => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f z ^ 2))]
      with n hn'
    exact (min_eq_left hn').symm
  · rw [integral_particleLaw_slices hm hp (hi n (particleLaw m ρ t))]
    refine integral_mono_ae (slice_integrable ht hm hp (hi n _)) hB ?_
    rw [restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with s hs hst
    haveI := particleSlice_probability (hp s) (hmass s hst)
    exact (integral_mono (hi n _) hs.1 (fun z => min_le_left _ _)).trans hs.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {H : ℝ × Cell d → ℝ}

/-- Uniform under translations of the observable, without any translation
of the particle density or the score. -/
theorem particle_shiftSquare (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (i : Fin N)
    (hi : Integrable (w i) (particleLaw (Measure.pi fun _ => torusVolume d) ρ t))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointScore (particleSlice ρ s) w e)
    (hH : Measurable H) (hb : ∀ᵐ s ∂volume, CellLp (fun x => H (s, x) ^ 2) M) :
    ∃ C, ShiftSquare ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map
      (timePosition i)) id H C := by
  let v := fun j z => ⟪w i z, e j⟫
  let B := fun s => sobolevAverageConstant d M + marginalCost d M *
    scoreVariation (particleSlice ρ s) v
  have hv (j) : Integrable (v j) (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) :=
    hi.inner_const _
  have hB : Integrable B (volume.restrict (Ioc 0 t)) :=
    (integrable_const _).add ((integrable_finset_sum _ fun j _ =>
      slice_integrable ht hm hp (hv j).norm).const_mul _)
  refine ⟨∫ s in Ioc 0 t, B s, fun a => ?_⟩
  have hπ : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hA : Measurable (fun z => H (id z + a) ^ 2) := (hH.comp (measurable_id.add_const a)).pow_const 2
  rw [SquareBound, integrable_map_measure hA.aestronglyMeasurable hπ.aemeasurable,
    integral_map hπ.aemeasurable hA.aestronglyMeasurable]
  refine square_of_slices (f := fun z => H (timePosition i z + a)) ht hm hp hmass hB
    (hH.comp (hπ.add_const a)) ?_
  have ha := (measurePreserving_add_right volume a.1).quasiMeasurePreserving.ae hb
  filter_upwards [hs, ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Icc,
    ae_all_iff.mpr fun j => integrable_particleSlice hm (hv j)] with s hjs hbs hst hv'
  haveI := particleSlice_probability (hp s) (hmass s hst)
  have h := (hjs.spatial i).shiftSquare ((measurable_pi_apply i).comp measurable_snd)
    (particleSlice_spatial_ae ρ s i) hv' hbs a.2
  have he : (fun z => H (timePosition i z + a) ^ 2) =ᵐ[particleSlice ρ s]
      fun z => H (s + a.1, z.2 i + a.2) ^ 2 := by
    filter_upwards [particleSlice_time ρ s] with z hz
    simp only [timePosition, hz]
    rfl
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans_le h.2⟩

end JabinWang
