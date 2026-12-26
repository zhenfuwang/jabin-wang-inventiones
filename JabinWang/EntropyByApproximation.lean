import JabinWang.ApproximationLimits

/-!
# Definition 2 by limits of ordinary pair integrals

Keep the density fixed and smooth only the kernel. Equation (6) asks
for one scalar limit per test, and (8) asks for a finite limit of the
summed divergence at almost every time. At finite initial entropy this
formulation is independent of the admissible approximating sequence.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual of equation (6) tends to zero on every compact time test. -/
def ParticleEquationByApproximation (ρ : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E)
    (F : Cell d → E) (L : ℕ → Fin d → Cell d → ℝ) (σN t : ℝ) : Prop :=
  let m := Measure.pi fun _ => torusVolume d
  let μ := particleLaw m ρ t
  ∀ φ, MovingConfiguration φ → CompactTime t φ →
    Integrable (regularParticleTest e F σN φ) μ ∧
    Tendsto (fun n => (∫ z, regularParticleTest e F σN φ z ∂μ) +
      functionInteraction μ (L n) e φ + (∫ x, ρ 0 x * φ (0, x) ∂m)) atTop (𝓝 0)

/-- The divergence in (8) is the limit of ordinary integrated
off-diagonal divergences, after summation over all particles. -/
def DissipationByApproximation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (f : Cell d → ℝ)
    (L : ℕ → Fin d → Cell d → ℝ) (σN s : ℝ) : Prop :=
  let m := Measure.pi fun _ => torusVolume d
  let μ := particleLaw m ρ s
  ∃ v : ℝ, Tendsto (fun n => functionDivergence μ (classicalDivergence (L n))) atTop (𝓝 v) ∧
    (↑(absoluteKL m (ρ s) + ENNReal.ofReal σN * totalFisher ρ w s) : EReal) ≤
      (absoluteKL m (ρ 0) : EReal) - (∫ z, liftSum N (fun _ => f) z ∂μ) - v

structure EntropySolutionByApproximation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (L : ℕ → Fin d → Cell d → ℝ)
    (σN t : ℝ) : Prop extends ProbabilityData ρ t where
  equation : ParticleEquationByApproximation ρ e F L σN t
  gradient : DistributionGradient ρ w e t
  measurableGradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, AEStronglyMeasurable (w i)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), DissipationByApproximation ρ w f L σN s

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {σN s t : ℝ}
  {κ : KernelDistribution d} {L : ℕ → Fin d → Cell d → ℝ}

omit [InnerProductSpace ℝ E] in
theorem DissipationByApproximation.fisher (hd : DissipationByApproximation ρ w f L σN s)
    (hσ : 0 < σN) (h : ProbabilityData ρ t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hs : s ≤ t) (hw : ∀ i, AEStronglyMeasurable (w i)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))) :
    FisherData ρ w s := by
  obtain ⟨v, _, he⟩ := hd
  apply (totalFisher_finite_iff h.measurable (h.nonneg_prefix hs) hw).mp
  intro hinf
  rw [← EReal.coe_ennreal_toReal h0, ← EReal.coe_sub, ← EReal.coe_sub, hinf,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ).ne', add_top, EReal.coe_ennreal_top,
    top_le_iff] at he
  exact EReal.coe_ne_top _ he

theorem SmoothKernelApproximation.dissipation_iff (h : SmoothKernelApproximation L κ)
    (ht : PairTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) e) :
    DissipationByApproximation ρ w f L σN s ↔ ExtendedDissipation ρ w f κ σN s := by
  constructor
  · rintro ⟨v, hv, hd⟩
    rw [tendsto_nhds_unique hv (h.production ht)] at hd
    exact hd
  · exact fun hd => ⟨_, h.production ht, hd⟩

theorem SmoothKernelApproximation.particle_iff (h : SmoothKernelApproximation L κ)
    (ht : 0 < t) (hp : ProbabilityData ρ t) (he : Orthonormal ℝ e)
    (hw : DistributionGradient ρ w e t)
    (hf : ∀ᵐ q ∂volume.restrict (Icc 0 t), FisherData ρ w q) :
    ParticleEquationByApproximation ρ e F L σN t ↔ CompactParticleEquation ρ e F κ σN t := by
  let m := Measure.pi fun _ : Fin N => torusVolume d
  let μ := particleLaw m ρ t
  have hl (φ) (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :=
    ((h.compact_drift ht hp he hw hf hφ hc).const_add
      (∫ z, regularParticleTest e F σN φ z ∂μ)).add_const (∫ x, ρ 0 x * φ (0, x) ∂m)
  constructor
  · intro ha φ hφ hc
    exact ⟨(ha φ hφ hc).1, tendsto_nhds_unique (hl φ hφ hc) (ha φ hφ hc).2⟩
  · intro ha φ hφ hc
    obtain ⟨hi, hz⟩ := ha φ hφ hc
    exact ⟨hi, by simpa only [μ, m, hz] using hl φ hφ hc⟩

theorem entropySolutionByApproximation_iff (ha : SmoothKernelApproximation L κ)
    (ht : 0 < t) (hσ : 0 < σN) (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    EntropySolutionByApproximation ρ w e F f L σN t ↔ CompactEntropySolution ρ w e F f κ σN t := by
  constructor
  · intro h
    have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s := by
      filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc, h.measurableGradient]
        with s hd hs hw
      exact hd.fisher hσ h.toProbabilityData h0 hs.2 hw
    refine ⟨h.toProbabilityData,
      (ha.particle_iff ht h.toProbabilityData e.orthonormal h.gradient hf).mp h.equation,
      h.gradient, h.measurableGradient, ?_⟩
    filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc, hf] with s hd hs hi
    exact (ha.dissipation_iff (h.toProbabilityData.pairTests e.orthonormal h.gradient hf hs hi)).mp hd
  · intro h
    obtain ⟨hk, hd⟩ := ha.convergence.limit
    have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s :=
      (ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
        (h.limits_closed ht hσ e hk hd hF h0 hs).1
    refine ⟨h.toProbabilityData,
      (ha.particle_iff ht h.toProbabilityData e.orthonormal h.gradient hf).mpr h.equation,
      h.gradient, h.measurableGradient, ?_⟩
    filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc, hf] with s hd' hs hi
    exact (ha.dissipation_iff (h.toProbabilityData.pairTests e.orthonormal h.gradient hf hs hi)).mpr hd'

end JabinWang
