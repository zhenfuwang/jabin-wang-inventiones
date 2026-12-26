import JabinWang.IntegrableParticle

/-!
# Equation (6) as a sum of ordinary pair integrals

For a compactly supported test one can first restrict to a time after
its support where Fisher information is finite. Equality with the
regularized equation then follows on the entire interval, including
when no endpoint bound on Fisher information is assumed.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {s t σN : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} {φ : ℝ × (Fin N → Cell d) → ℝ}
  {K : Fin d → Cell d → ℝ}

/-- Absolute convergence of the individual terms of the interaction on
each compactly supported test. -/
def FunctionInteractionIntegrable (μ : Measure (ℝ × (Fin N → Cell d)))
    (K : Fin d → Cell d → ℝ) (e : Fin d → E) (t : ℝ) : Prop :=
  ∀ φ, MovingConfiguration φ → CompactTime t φ →
    ∀ i j, PairIntegrable μ i (fun z => ⟪(movingTest e φ).grad i z, e j⟫) (K j)

/-- Weak particle equation without regularization. -/
def FunctionParticleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E) (K : Fin d → Cell d → ℝ) (σN t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m ρ t
  FunctionInteractionIntegrable μ K e t ∧
    ∀ φ, MovingConfiguration φ → CompactTime t φ →
      Integrable (regularParticleTest e F σN φ) μ ∧
      (∫ z, regularParticleTest e F σN φ z ∂μ) + functionInteraction μ K e φ +
        (∫ x, ρ 0 x * φ (0, x) ∂m) = 0

theorem FunctionParticleEquation.congr (h : FunctionParticleEquation ρ e F K σN t)
    (hv : ParticleVersion ρ q t) : FunctionParticleEquation q e F K σN t := by
  unfold FunctionParticleEquation
  dsimp only
  rw [← hv.law le_rfl]
  refine ⟨h.1, fun ψ hψ hc => ?_⟩
  have he : (∫ x, q 0 x * ψ (0, x) ∂Measure.pi fun _ => torusVolume d) =
      ∫ x, ρ 0 x * ψ (0, x) ∂Measure.pi fun _ => torusVolume d :=
    integral_congr_ae (hv.initial.symm.mul (ae_eq_refl _))
  rw [he]
  exact h.2 ψ hψ hc

theorem ProbabilityData.interaction_eq (h : ProbabilityData ρ t)
    (ht : 0 < t) (he : Orthonormal ℝ e) (hw : DistributionGradient ρ w e t)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hk : NegSobolev κ) (hK : ∀ j, KernelDensity κ j (K j))
    (hi : FunctionInteractionIntegrable (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) K e t)
    (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :
    let ν := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
    particleInteraction ν κ e φ = functionInteraction ν K e φ := by
  obtain ⟨a, ha, hz⟩ := hc.cut ht
  obtain ⟨s, hs, hs'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hf)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr ha.2)
  have hs0 : s ∈ Icc 0 t := ⟨ha.1.le.trans hs'.1.le, hs'.2.le⟩
  have hg (i j) : ∀ z, s < z.1 → ⟪(movingTest e φ).grad i z, e j⟫ = 0 := by
    intro z hq
    exact (congrArg (fun v => ⟪v, e j⟫)
      (movingTest_grad_zero (e := e) (hz z.1 (hs'.1.trans hq)) i z.2)).trans (inner_zero_left _)
  have heq := (h.pairTests he hw hf hs0 (hs hs0)).interaction hk hK hφ
    (fun i j l hil => (hi φ hφ hc i j l hil).mono_measure (particleLaw_mono _ ρ hs0.2))
  simp only [particleInteraction, functionInteraction, particleAction,
    fun i j => pairRow_extend (ρ := ρ) hs0.2 (hg i j)]
  exact heq

theorem functionParticle_iff_compact (h : ProbabilityData ρ t)
    (ht : 0 < t) (he : Orthonormal ℝ e) (hw : DistributionGradient ρ w e t)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hk : NegSobolev κ) (hK : ∀ j, KernelDensity κ j (K j)) :
    FunctionParticleEquation ρ e F K σN t ↔
      FunctionInteractionIntegrable (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) K e t ∧
      CompactParticleEquation ρ e F κ σN t := by
  constructor
  · intro ha
    refine ⟨ha.1, fun φ hφ hc => ?_⟩
    rw [h.interaction_eq ht he hw hf hk hK ha.1 hφ hc]
    exact ha.2 _ hφ hc
  · rintro ⟨hi, ha⟩
    refine ⟨hi, fun φ hφ hc => ?_⟩
    rw [← h.interaction_eq ht he hw hf hk hK hi hφ hc]
    exact ha _ hφ hc

end JabinWang
