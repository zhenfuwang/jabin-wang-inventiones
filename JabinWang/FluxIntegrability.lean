import JabinWang.TorusFlux

/-!
# Integrability of the time-dependent flux action

The potential representation of the source is jointly measurable. Its
diffusion term is integrable by the spatial Hessian bounds. The transport
term uses only integrability of the external velocity components, since
the spatial gradient of the reference density is essentially bounded.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {e : Fin d → E}
  {K t c M : ℝ}

private theorem cell_product_bound {g : ℝ × Cell d → ℝ} {C : ℝ}
    (hm : Measurable g)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume, |g (s, x)| ≤ C) :
    ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (torusVolume d), ‖g z‖ ≤ C := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr ?_
  filter_upwards [hb] with s hs
  exact ae_restrict_of_ae hs

/-- The measurable version of the source belongs to L¹ on the product
of the time interval and the torus. -/
theorem KernelSplit.splitSource_integrable (hk : KernelSplit κ W U K)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2)) (σ : ℝ) :
    Integrable (Function.uncurry (splitSource W U F f r P e σ))
      ((volume.restrict (Icc 0 t)).prod (torusVolume d)) := by
  let m := volume.restrict (Icc 0 t)
  let μ := m.prod (torusVolume d)
  have hess (k) : Integrable (fun z => (P z.1).hess k z.2) μ := by
    have hm := (hh k).aestronglyMeasurable (μ := μ)
    refine (integrable_prod_iff hm).mpr ⟨hr.spatial.mono fun _ hs => (hs.hess k).first.1, ?_⟩
    refine (integrable_const M).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hr.spatial] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hs.hess k).first.2
  obtain ⟨B, hB⟩ := hk.bounded_mean he hr hM
  obtain ⟨C, hC⟩ := hr.bounded_density_grad hM
  have hmean : ∀ᵐ z ∂μ, ‖meanVelocity W U r P e z.1 z.2‖ ≤ B ∧
      |meanDivergence U P z.1 z.2| ≤ B := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB] with z hz
    exact hz z.2
  have hvel (i : Fin d) : Integrable
      (fun z => ⟪F z.2 + meanVelocity W U r P e z.1 z.2, e i⟫ * (P z.1).grad i z.2) μ := by
    have hi : Integrable (fun x => ⟪F x, e i⟫) (torusVolume d) :=
      hF.distributional.tests.integrable_inner measurable_id i
    have hd := hk.drift_measurable (a := 0) hF.distributional.externalField hr.measurable hg
    have hmeas := (hd.inner (stronglyMeasurable_const (b := e i))).measurable.mul (hg i)
    have hgrad := cell_product_bound (hg i)
      (hC.mono fun _ hs => hs.mono fun _ hx => hx.2 i)
    refine (((hi.abs.comp_snd m).add (integrable_const B)).mul_const C).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [hmean, hgrad] with z hz hz'
    have hinner := abs_real_inner_le_norm (meanVelocity W U r P e z.1 z.2) (e i)
    rw [he.norm_eq_one, mul_one] at hinner
    rw [norm_mul, inner_add_left, Real.norm_eq_abs]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl (hinner.trans hz.1)))
      hz' (norm_nonneg _) (add_nonneg (abs_nonneg _) ((norm_nonneg _).trans hz.1))
  have hdiv : Integrable (fun z => meanDivergence U P z.1 z.2) μ :=
    Integrable.of_bound (meanDivergence_measurable hk.vector_meas hg).aestronglyMeasurable B
      (hmean.mono fun _ hz => hz.2)
  have hf : Integrable f (torusVolume d) := hF.div_mem.integrable (by simp)
  have hdens := cell_product_bound hr.measurable (hC.mono fun _ hs => hs.mono fun _ hx => hx.1)
  exact ((integrable_finset_sum Finset.univ fun j _ => hess (finProdFinEquiv (j, j))).const_mul σ).sub
    ((integrable_finset_sum Finset.univ fun i _ => hvel i).add
      (((hf.comp_snd m).add hdiv).bdd_mul' hr.measurable.aestronglyMeasurable hdens))

/-- The flux action is integrable in time for each smooth periodic test.
The values on exceptional slices need no measurability assumption. -/
theorem KernelSplit.cellFluxAction_intervalIntegrable (hk : KernelSplit κ W U K)
    (ht : 0 ≤ t) (hr : SobolevSlab r P t c M)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (σ : ℝ) {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    IntervalIntegrable (fun s => cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ)
      volume 0 t := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    exact IntervalIntegrable.refl
  obtain ⟨s, hs, hst⟩ := (Measure.dense_of_ae
    (ae_imp_of_ae_restrict hr.spatial)).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht)
  have hM := ENNReal.toReal_nonneg.trans (hs (Ioo_subset_Icc_self hst)).density.bound
  have hi := hk.splitSource_integrable hr hM he hF hg hh σ
  obtain ⟨B, hB⟩ := hψ.bounded
  have hp := hi.bdd_mul (hψ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    ⟨B, fun z => hB z.2⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
  refine hp.integral_prod_left.congr ?_
  filter_upwards [hr.spatial, hk.source_eq (F := F) (f := f) (e := e) (σ := σ) hr] with q hq hq'
  simp only [Function.comp_apply, Function.uncurry_apply_pair, hq', hk.source_pairing hq he hF σ hψ,
    mul_comm]

/-- The full right-hand integrand of the weak time equation is integrable. -/
theorem KernelSplit.cellFluxAction_mul_intervalIntegrable (hk : KernelSplit κ W U K)
    (ht : 0 ≤ t) (hr : SobolevSlab r P t c M)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (σ : ℝ) {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) {η : ℝ → ℝ} (hη : Continuous η) :
    IntervalIntegrable (fun s => cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ * η s)
      volume 0 t :=
  (hk.cellFluxAction_intervalIntegrable ht hr he hF hg hh σ hψ).mul_continuousOn hη.continuousOn

end JabinWang
