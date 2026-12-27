import JabinWang.MarginalGradient
import JabinWang.FisherProjection
import JabinWang.IntrinsicFisher
import JabinWang.LabelProjection

/-!
# Weak spatial derivatives on a finite Fisher slab

Keep the original measurable particle densities throughout. Normalization
is only imposed at time zero and almost every time. This interface also
applies to marginal flows, which need not solve a closed particle equation.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {s t : ℝ}

structure GradientSlab (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (t : ℝ) : Prop where
  probability : ProbabilityData ρ t
  fisher : FisherData ρ w t
  slices : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s

theorem ProbabilityData.integrable (h : ProbabilityData ρ t) :
    Integrable (Function.uncurry ρ) (configurationMeasure (torusVolume d) N t) := by
  obtain ⟨q, hq, hp, hn⟩ := h.version
  exact (integrable_configuration_density hq.measurable' hp (s := t) (fun s _ => hn s)).congr
    (hq.on_prefix le_rfl).symm

theorem ProbabilityData.marginal (h : ProbabilityData ρ t) (a : Fin k ↪ Fin N) :
    ProbabilityData (marginalFlow (torusVolume d) a ρ) t :=
  ⟨measurable_marginalFlow _ a h.measurable,
    ⟨marginalDensity_nonneg a h.initial.1, marginalDensity_mass a h.initial.2⟩,
    h.probability.mono fun _ hs => ⟨marginalDensity_nonneg a hs.1, marginalDensity_mass a hs.2⟩⟩

omit [InnerProductSpace ℝ E] in
theorem FisherData.congr_density (h : FisherData ρ w t)
    (he : Function.uncurry ρ =ᵐ[configurationMeasure (torusVolume d) N t] Function.uncurry q) :
    FisherData q w t := by
  refine ⟨h.measurable, fun i => ?_, fun i => (h.fisher i).congr ?_⟩
  · filter_upwards [h.vacuum i, he] with z hz hx using fun hh => hz (hx.trans hh)
  · filter_upwards [he] with z hz
    exact congrArg (‖w i z‖ ^ 2 / ·) hz

omit [InnerProductSpace ℝ E] in
theorem FisherData.integrable (h : FisherData ρ w t) (hp : ProbabilityData ρ t) (i : Fin N) :
    Integrable (w i) (configurationMeasure (torusVolume d) N t) := by
  refine (hp.integrable.add (h.fisher i)).mono' (h.measurable i) ?_
  filter_upwards [hp.nonneg_prefix le_rfl, h.vacuum i] with z hz hv
  change ‖w i z‖ ≤ ρ z.1 z.2 + ‖w i z‖ ^ 2 / ρ z.1 z.2
  rcases hz.eq_or_lt with h0 | hpos
  · simp [hv h0.symm, h0.symm]
  · rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith only [sq_nonneg (‖w i z‖ - ρ z.1 z.2), mul_nonneg (norm_nonneg (w i z)) hpos.le]

theorem GradientSlab.data (h : GradientSlab ρ w e t) (i : Fin N) :
    DensityGradientData (configurationMeasure (torusVolume d) N t) (Function.uncurry ρ) (w i) :=
  ⟨h.probability.nonneg_prefix le_rfl, h.probability.integrable,
    h.fisher.integrable h.probability i, h.fisher.vacuum i⟩

theorem JointGradient.congr_density (h : JointGradient ρ w e s)
    (he : ρ s =ᵐ[Measure.pi fun _ => torusVolume d] q s) : JointGradient q w e s := by
  intro i j φ hφ
  exact (integral_congr_ae (he.symm.mul (ae_eq_refl _))).trans (h i j φ hφ)

theorem GradientSlab.distribution (h : GradientSlab ρ w e t) : DistributionGradient ρ w e t :=
  distributionGradient_of_joint h.slices

theorem GradientSlab.of_distribution (e : OrthonormalBasis (Fin d) ℝ E)
    (hp : ProbabilityData ρ t) (hf : FisherData ρ w t) (hg : DistributionGradient ρ w e t) :
    GradientSlab ρ w e t := by
  obtain ⟨q, hq, hpos, hm⟩ := hp.version
  have hqf := hf.congr_density (hq.on_prefix le_rfl)
  have hs := (hg.congr hq).slices hq.measurable' hpos (fun s _ => hm s) e.orthonormal
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ha => hqf.restrict ha.2)
  exact ⟨hp, hf, (hs.and hq.agree).mono fun _ ha => ha.1.congr_density ha.2.symm⟩

theorem CompactEntropySolution.gradientSlab {F : Cell d → E} {f : Cell d → ℝ}
    {κ : KernelDistribution d} {σN : ℝ} (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    GradientSlab ρ w e t :=
  GradientSlab.of_distribution e h.toProbabilityData
    (h.limits_closed ht hσ e hk hd hF h0 (right_mem_Icc.mpr ht.le)).1 h.gradient

end JabinWang
