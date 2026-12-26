import JabinWang.EntropyByApproximation
import JabinWang.FluxByApproximation

/-!
# Common traces for all smooth kernel approximations

Replacing the density by a representative preserves the scalar limits.
At finite initial entropy the same traces solve the equations and obey
the entropy inequality for every admissible choice of approximants.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {κ : KernelDistribution d} {L : ℕ → Fin d → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {t σ σN c : ℝ} {S : Set ℝ}

theorem EntropySolutionByApproximation.congr (h : EntropySolutionByApproximation ρ w e F f L σN t)
    (hv : ParticleVersion ρ q t) : EntropySolutionByApproximation q w e F f L σN t := by
  refine ⟨h.toProbabilityData.congr hv, ?_, h.gradient.congr hv, h.measurableGradient, ?_⟩
  · intro φ hφ hc
    have he : (∫ x, q 0 x * φ (0, x) ∂Measure.pi fun _ => torusVolume d) =
        ∫ x, ρ 0 x * φ (0, x) ∂Measure.pi fun _ => torusVolume d :=
      integral_congr_ae (hv.initial.symm.mul (ae_eq_refl _))
    rw [← hv.law le_rfl, he]
    exact h.equation φ hφ hc
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hv.agree, h.dissipation] with s hs he hd
    dsimp only [DissipationByApproximation, absoluteKL] at hd ⊢
    rw [densityKL_congr he (ae_eq_refl _), densityKL_congr hv.initial (ae_eq_refl _),
      hv.totalFisher hs.2, hv.law hs.2] at hd
    exact hd

theorem ClosedEntropySolution.approximation (h : ClosedEntropySolution ρ w e F f κ σN t)
    (ha : SmoothKernelApproximation L κ) (ht : 0 < t)
    (he : Orthonormal ℝ e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    EntropySolutionByApproximation ρ w e F f L σN t ∧
      ∀ s ∈ Icc 0 t, DissipationByApproximation ρ w f L σN s := by
  have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => (h.finiteAt h0 s hs).fisher
  have hd (s) (hs : s ∈ Icc 0 t) : DissipationByApproximation ρ w f L σN s :=
    (ha.dissipation_iff (h.toProbabilityData.pairTests he h.gradient hf hs
      (h.finiteAt h0 s hs).fisher)).mpr (h.inequality s hs)
  exact ⟨⟨h.toProbabilityData, (ha.particle_iff ht h.toProbabilityData he h.gradient hf).mpr
    h.equation, h.gradient, h.measurableGradient, (ae_restrict_mem measurableSet_Icc).mono hd⟩, hd⟩

/-- The original approximation is retained even for infinite initial entropy.
In the finite case the same solution works for all approximations. -/
def ApproximationEstimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (L : ℕ → Fin d → Cell d → ℝ) (t σ σN c : ℝ) (S : Set ℝ := Ici 1) : Prop :=
  ∃ v q, ReferenceVersion r v t c ∧ TorusReference v t c S ∧
    (∀ L', SmoothKernelApproximation L' κ → FluxEquationByApproximation L' F v e σ t) ∧
    ParticleVersion ρ q t ∧ EntropySolutionByApproximation q w e F f L σN t ∧
    (∀ s x, 0 ≤ q s x) ∧ (∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
    FirstOrder.extendedUpper q v κ f t σ σN c = FirstOrder.extendedUpper ρ r κ f t σ σN c ∧
    (∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s) ∧
    (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
      ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c) ∧
      ClosedEntropySolution q w e F f κ σN t ∧
      ∀ L', SmoothKernelApproximation L' κ → EntropySolutionByApproximation q w e F f L' σN t ∧
        ∀ s ∈ Icc 0 t, DissipationByApproximation q w f L' σN s)

theorem ApproximationEstimate.inequality (h : ApproximationEstimate ρ r w e F f κ L t σ σN c S) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s := by
  obtain ⟨v, q, hv, _, _, hq, _, _, _, _, hb, _⟩ := h
  filter_upwards [hv.agree, hq.agree, ae_restrict_mem measurableSet_Icc] with s he he' hs
  rw [particleKL_congr he' (show r s =ᵐ[torusVolume d] v s from ae_restrict_of_ae he.symm)]
  exact hb s hs

theorem ApproximationEstimate.continuous (h : ApproximationEstimate ρ r w e F f κ L t σ σN c S)
    (ht : 0 < t) (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρ : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s := by
  obtain ⟨v, q, hv, _, _, _, _, _, _, _, hb, htr⟩ := h
  intro s hs
  by_cases h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞
  · have he := (htr h0).1.eq_of_jointConvergence hs
      (p := ρ s) fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
    rw [← hv.eq_of_continuous ht hr hv.agree hs, ← particleKL_congr he (ae_eq_refl (v s))]
    exact hb s hs
  · rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp h0)]
    exact le_top

end JabinWang
