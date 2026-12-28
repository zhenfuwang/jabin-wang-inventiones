import JabinWang.ShearHeatBound

/-!
# A necessary concentration condition for the initial law of a shear
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ} {s : ℝ}

/-- A finite current along a prefix forces the localized transverse heat
pairings to vanish even after multiplying by a negative power of r. -/
theorem heat_limit (hm : 0 < m) (ha : 0 ≤ a)
    (hη : ContDiff ℝ ∞ η) (σ : ℝ) (i : Fin N)
    (hi : Integrable (fun z => power a (observe i z.2)) (particleLaw (base N m) ρ s)) :
    Tendsto (fun r : ℝ => r ^ ((2 : ℝ) - a) *
      ∫ z, heat σ (cutoff m r) η z.1 (observe i z.2) ∂particleLaw (base N m) ρ s)
      (𝓝[>] 0) (𝓝 0) := by
  let μ := particleLaw (base N m) ρ s
  have hc : ∀ᵐ z ∂μ, observe i z.2 ∈ testCell m ∧ 0 < radius (observe i z.2) := by
    have hy : ∀ᵐ y ∂torusVolume m, y ∈ testCell m :=
      ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
      ((observe_preserving m i).quasiMeasurePreserving.ae (hy.and (radius_pos hm))))
  obtain ⟨C,_,hC⟩ := heat_bound m ha σ s hη
  let f := fun r (z : Slab N m) =>
    r ^ ((2:ℝ) - a) * heat σ (cutoff m r) η z.1 (observe i z.2)
  suffices h : Tendsto (fun r => ∫ z, f r z ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : Slab N m, (0:ℝ) ∂μ)) by
    simpa only [f,μ,integral_const_mul,integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => C * power a (observe i z.2)) ?_ ?_ (hi.const_mul C) ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    have hu := heat_continuous σ (cutoff_periodic m hr.1) hη
    exact (continuous_const.mul (hu.comp
      (continuous_fst.prodMk ((observe i).continuous.comp continuous_snd)))).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    filter_upwards [hc,particleLaw_time _ ρ s] with z hz ht
    exact hC r hr _ hz.1 hz.2 _ ht
  filter_upwards [hc] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, Ioc_mem_nhdsGT hz.2] with r hr h
  have h' : r / 4 < radius (observe i z.2) := by linarith [hr.1,h.2]
  simp [f,heat_away hr.1 hr.2 hz.1 h']

/-- A comparison almost everywhere on a single cell suffices. A
bounded modification of the singular profile is harmless. -/
def Dominates (g : Cell m → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ y ∂torusVolume m, power a y ≤ C * (1 + ‖g y‖)

theorem dominates_self (m : ℕ) (a : ℝ) : Dominates (power (m := m) a) a :=
  ⟨1,ae_of_all _ fun y => by
    rw [one_mul,Real.norm_of_nonneg (power_nonneg _ _)]
    exact le_add_of_nonneg_left zero_le_one⟩

theorem current_prefix (hg : Measurable g) (hd : Dominates g a) (hT : 0 < T) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hm : Measurable (Function.uncurry ρ)) (hn : ∀ t x, 0 ≤ ρ t x)
    (hp : ∀ t ∈ Icc 0 T, (∫ x, ρ t x ∂base N m) = 1)
    (h : CompactParticleEquation ρ e (field e g) κ σ T) :
    ∃ s ∈ Ioo 0 T, ∀ i : Fin N, Integrable (fun z => power a (observe i z.2))
      (particleLaw (base N m) ρ s) := by
  have hF : StronglyMeasurable (field e g) :=
    (hg.comp (transverse_preserving m).measurable).stronglyMeasurable.smul
      stronglyMeasurable_const
  obtain ⟨u,hu,hut⟩ := exists_between hT
  have hc := ((h.current hm hn hp).restrict hu.le hut).integrable_field hm hn hF
    (norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
      simpa only [real_inner_comm v] using (e.sum_repr' v).symm))
  obtain ⟨s,hs,hs'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hc)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hu)
  refine ⟨s,⟨hs'.1,hs'.2.trans hut⟩,fun i => ?_⟩
  obtain ⟨C,hC⟩ := hd
  haveI := particleLaw_finite (ν := torusVolume (m+1)) (s := s) hm hn
    (fun t ht => hp t (Icc_subset_Icc_right (hs'.2.trans hut).le ht))
  have hv := ((integrable_const (1:ℝ)).add (hs (Ioo_subset_Icc_self hs') i).norm).const_mul C
  refine hv.mono' ((power_measurable m a).comp
    ((observe i).continuous.measurable.comp measurable_snd)).aestronglyMeasurable ?_
  have ha : ∀ᵐ z ∂particleLaw (base N m) ρ s,
      power a (observe i z.2) ≤ C * (1 + ‖g (observe i z.2)‖) :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
      ((observe_preserving m i).quasiMeasurePreserving.ae hC))
  filter_upwards [ha] with z hz
  simpa only [Real.norm_of_nonneg (power_nonneg _ _),Pi.add_apply,norm_field e.orthonormal,
    observe_apply] using hz

/-- Only probability data and equation (6) are used. This necessary
condition therefore also holds without the entropy inequality. -/
theorem trace_condition (hm : 0 < m) (ha : 0 ≤ a) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : Parallel κ)
    (hg : Measurable g) (hd : Dominates g a) (hp : ProbabilityData ρ T)
    (h : CompactParticleEquation ρ e (field e g) κ σ T) (i : Fin N) :
    Tendsto (fun r : ℝ => r ^ ((2:ℝ) - a) *
      ∫ x, ρ 0 x * cutoff m r (observe i x) ∂base N m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨q,hv,hn,hq⟩ := hp.version
  have h' := h.congr hv
  obtain ⟨s,hs,hi⟩ := current_prefix hg hd hT e hv.measurable' hn (fun t _ => hq t) h'
  obtain ⟨η,hη,h₀⟩ := early_cutoff (le_refl _) hs.1
  have he : η 0 = 1 := (h₀ 0 ⟨le_rfl,le_rfl⟩).eq_of_nhds
  have hd := (heat_limit hm ha hη.smooth σ i (hi i)).neg
  rw [neg_zero] at hd
  refine hd.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have hi₀ : (∫ x, ρ 0 x * cutoff m r (observe i x) ∂base N m) =
      ∫ x, q 0 x * cutoff m r (observe i x) ∂base N m :=
    integral_congr_ae (hv.initial.mul (ae_eq_refl (fun x => cutoff m r (observe i x))))
  rw [hi₀,weak_heat e.orthonormal hk h' hs.2.le hη he (cutoff_periodic m hr.1),mul_neg]

end

end Shear

end JabinWang
