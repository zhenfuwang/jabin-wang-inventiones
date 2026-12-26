import JabinWang.CompactBalance
import JabinWang.ExtendedDefinition2

/-!
# Definition 2 with a single equation on compactly supported tests

The inputs are the probability data, equation (6), and inequality
(8) with a measurable weak gradient. Under finite initial entropy they
are equivalent to the finite, disintegrated formulation. In particular,
no condition on the external current is added to the equation.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 2 for a given weak gradient. -/
structure CompactEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop extends ProbabilityData ρ t where
  equation : CompactParticleEquation ρ e F κ σN t
  gradient : DistributionGradient ρ w e t
  measurableGradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, AEStronglyMeasurable (w i)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), ExtendedDissipation ρ w f κ σN s

/-- A density is an entropy solution when its weak gradient gives (8).
The gradient need not be chosen as a parameter of Theorem 1. -/
def EntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d) (σN t : ℝ) : Prop :=
  ∃ w, CompactEntropySolution ρ w e F f κ σN t

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σN : ℝ}

omit [InnerProductSpace ℝ E] in
theorem ParticleVersion.totalFisher (h : ParticleVersion ρ q t) (hs : s ≤ t) :
    JabinWang.totalFisher ρ w s = JabinWang.totalFisher q w s := by
  refine Finset.sum_congr rfl fun i _ => lintegral_congr_ae ?_
  filter_upwards [h.on_prefix hs] with z hz
  exact congrArg (fun r => fisherIntegrand r (w i z)) hz

omit [InnerProductSpace ℝ E] in
theorem ParticleVersion.extendedDissipation (h : ParticleVersion ρ q t) (hs : s ≤ t)
    (he : ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s) :
    ExtendedDissipation ρ w f κ σN s ↔ ExtendedDissipation q w f κ σN s := by
  dsimp only [ExtendedDissipation, absoluteKL]
  rw [densityKL_congr he (ae_eq_refl _), densityKL_congr h.initial (ae_eq_refl _),
    h.totalFisher hs, h.law hs]

theorem CompactEntropySolution.congr (h : CompactEntropySolution ρ w e F f κ σN t)
    (hv : ParticleVersion ρ q t) : CompactEntropySolution q w e F f κ σN t := by
  refine ⟨h.toProbabilityData.congr hv, h.equation.congr hv, h.gradient.congr hv,
    h.measurableGradient, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hv.agree, h.dissipation] with s hs he hd
  exact (hv.extendedDissipation hs.2 he).mp hd

theorem CompactEntropySolution.testing (h : CompactEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hm : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    ParticleTestingData ρ w e F t := by
  have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.dissipation, h.measurableGradient]
      with s hs hd hw
    exact ((extendedDissipation_iff hσ h.toProbabilityData h0 hs.2 (ae_of_all _ (hp s))
      (hm s hs) hw).mp hd).2.1
  exact ⟨h.measurable, hp, hm, h.gradient.slices h.measurable hp hm he hf, hf,
    h.equation.current h.measurable hp hm⟩

theorem CompactEntropySolution.finite (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    WeakEntropySolution ρ w e F f κ σN t := by
  obtain ⟨p, hv, hp, hm⟩ := h.toProbabilityData.version
  have hq := h.congr hv
  have h0' : absoluteKL (Measure.pi fun _ => torusVolume d) (p 0) ≠ ∞ := by
    unfold absoluteKL
    rw [← densityKL_congr hv.initial (ae_eq_refl _)]
    exact h0
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hb := hq.testing hσ e.orthonormal h0' hp (fun s _ => hm s)
  have hi := (hb.equation_iff ht e.orthonormal hn hF (kernelSplit_chosen hk hd)).mp hq.equation
  have hs : ExtendedEntropySolution p w e F f κ σN t :=
    ⟨hq.toProbabilityData, hq.gradient, hq.measurableGradient, hb.current, hi, hq.dissipation⟩
  exact (hs.finite hσ h0').congr ht.le hv.symm

theorem WeakEntropySolution.compact (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : WeakEntropySolution ρ w e F f κ σN t) :
    CompactEntropySolution ρ w e F f κ σN t := by
  obtain ⟨p, hv, hp⟩ := (weakEntropySolution_iff ht.le e.orthonormal).mp h
  have hb : ParticleTestingData p w e F t :=
    ⟨hp.measurable, hp.nonneg, hp.mass, hp.gradient, hp.fisher, hp.current⟩
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hi := (hb.equation_iff ht e.orthonormal hn hF (kernelSplit_chosen hk hd)).mpr hp.equation
  have h' := h.extended hσ
  exact ⟨h.toProbabilityData, hi.congr hv.symm, h.gradient, h'.measurableGradient, h'.dissipation⟩

theorem compactEntropySolution_finite_iff (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F) :
    CompactEntropySolution ρ w e F f κ σN t ∧
      absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ ↔
    WeakEntropySolution ρ w e F f κ σN t :=
  ⟨fun h => h.1.finite ht hσ e hk hd hF h.2, fun h => ⟨h.compact ht hσ e hk hd hF, h.finite_initial⟩⟩

end JabinWang
