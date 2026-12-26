import JabinWang.DistributionGradient
import JabinWang.VersionEstimate

/-!
# Definition 2 for almost-everywhere density data

Use the initial probability law and the measurable space-time density,
with positivity and mass at almost every time. The weak gradient is
specified in distributions. No simultaneous set of good slices, time
continuity or final law is required. Equation (6), its regular current
and inequality (8) use the original field and distributional kernel.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite-integral interpretation of Definition 2. The Fisher term
uses the weak gradient with value zero on the vacuum. All assumptions
are independent of the reference solution and of a potential split. -/
structure WeakEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop extends ProbabilityData ρ t where
  initialEntropy : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x))
    (Measure.pi fun _ => torusVolume d)
  entropy : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)
  gradient : DistributionGradient ρ w e t
  fisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s
  current : InteriorCurrent ρ F e t
  equation : InteriorParticleEquation ρ e F κ σN t
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), KernelDissipation ρ w f κ σN s

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σN t : ℝ}

/-- The normalized formulation always supplies the distributional one. -/
theorem InteriorEntropySolution.weak (h : InteriorEntropySolution ρ w e F f κ σN t)
    (ht : 0 ≤ t) : WeakEntropySolution ρ w e F f κ σN t := by
  refine ⟨⟨h.measurable, ⟨ae_of_all _ (h.nonneg 0), h.mass 0 (left_mem_Icc.mpr ht)⟩, ?_⟩,
    h.initial, h.entropy, distributionGradient_of_joint h.gradient, h.fisher, h.current,
    h.equation, h.dissipation⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ⟨ae_of_all _ (h.nonneg s), h.mass s hs⟩

theorem ProbabilityData.congr (h : ProbabilityData ρ t) (he : ParticleVersion ρ q t) :
    ProbabilityData q t := by
  have hp {s} (hs : ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s)
      (hρ : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ s x) :
      ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ q s x := by
    filter_upwards [hs, hρ] with x hx hx'
    rwa [← hx]
  refine ⟨he.measurable', ⟨hp he.initial h.initial.1,
    (integral_congr_ae he.initial.symm).trans h.initial.2⟩, ?_⟩
  filter_upwards [h.probability, he.agree] with s hs heq
  exact ⟨hp heq hs.1, (integral_congr_ae heq.symm).trans hs.2⟩

theorem WeakEntropySolution.congr (h : WeakEntropySolution ρ w e F f κ σN t)
    (ht : 0 ≤ t) (he : ParticleVersion ρ q t) : WeakEntropySolution q w e F f κ σN t := by
  refine ⟨h.toProbabilityData.congr he, ParticleVersion.entropy_integrable he.initial h.initialEntropy,
    ?_, h.gradient.congr he, ?_, he.current h.current, he.equation ht h.equation,
    he.dissipation h.dissipation⟩
  · filter_upwards [h.entropy, he.agree] with s hi hs
    exact ParticleVersion.entropy_integrable hs hi
  · filter_upwards [h.fisher, ae_restrict_mem measurableSet_Icc] with s hf hs
    exact he.fisher hs.2 hf

/-- Any normalized version satisfies the stronger slice formulation
with the same gradient and the same current. -/
theorem WeakEntropySolution.normalized (h : WeakEntropySolution ρ w e F f κ σN t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hv : ParticleVersion ρ q t)
    (hp : ∀ s x, 0 ≤ q s x)
    (hm : ∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    InteriorEntropySolution q w e F f κ σN t := by
  have hq := h.congr ht hv
  exact ⟨hq.measurable, hp, hm, hq.initialEntropy, hq.entropy,
    hq.gradient.slices hq.measurable hp hm he hq.fisher, hq.fisher, hq.current,
    hq.equation, hq.dissipation⟩

/-- The new assumptions are precisely the existence of a normalized
version satisfying the local formulation of the solution. -/
theorem weakEntropySolution_iff (ht : 0 ≤ t) (he : Orthonormal ℝ e) :
    WeakEntropySolution ρ w e F f κ σN t ↔
      ∃ q, ParticleVersion ρ q t ∧ InteriorEntropySolution q w e F f κ σN t := by
  constructor
  · intro h
    obtain ⟨q, hv, hp, hm⟩ := h.toProbabilityData.version
    exact ⟨q, hv, h.normalized ht he hv hp (fun s _ => hm s)⟩
  · rintro ⟨q, hv, hq⟩
    exact (hq.weak ht).congr ht hv.symm

end JabinWang
