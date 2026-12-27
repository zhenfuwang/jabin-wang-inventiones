import JabinWang.PrefixBalance
import JabinWang.ClosedProduction

/-!
# Integrating a moving particle test up to a specified time

The external current is integrable on every shorter interval by the
compact-time weak formulation. To include the final time, it suffices
to check that same integrability on the closed interval.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finiteness of the external flux against the particle law. -/
def ParticleCurrent (ρ : ℝ → (Fin N → Cell d) → ℝ) (F : Cell d → E) (s : ℝ) : Prop :=
  ∀ i : Fin N, Integrable (fun z => F (z.2 i))
    (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {s t σN K : ℝ}
  {φ : ℝ × (Fin N → Cell d) → ℝ}

omit [InnerProductSpace ℝ E] in
theorem ParticleVersion.current_iff (hv : ParticleVersion ρ q t) (hs : s ≤ t) :
    ParticleCurrent ρ F s ↔ ParticleCurrent q F s := by
  unfold ParticleCurrent
  rw [hv.law hs]

theorem ParticleTestingData.current_before (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hs : s ∈ Ico 0 t) : ParticleCurrent ρ F s := by
  obtain ⟨a, hsa, hat⟩ := exists_between hs.2
  obtain ⟨u, hu, _, hi⟩ := h.good_time he hn hF (show a ∈ Ioo 0 t from
    ⟨hs.1.trans_lt hsa, hat⟩)
  exact fun i => (hi i).mono_measure (particleLaw_mono _ _ (hsa.trans hu.1).le)

/-- The time integral of the rate agrees with the distributional action
on the joint test, including the off-diagonal regularization limits. -/
theorem ParticleTestingData.rate_at (h : ParticleTestingData ρ w e F t)
    (hs : s ∈ Icc 0 t) (hfi : FisherData ρ w s)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hF : ParticleCurrent ρ F s) (hφ : MovingConfiguration φ) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let B := fun u => kernelConfiguration ρ e F κ (fun x => φ (u, x)) u
    PairLimits μ κ e (movingTest e φ) ∧ IntervalIntegrable B volume 0 s ∧
    Integrable (regularParticleTest e F σN φ) μ ∧
      IntervalIntegrable (particleRate ρ e F κ σN φ) volume 0 s ∧
      (∫ z, regularParticleTest e F σN φ z ∂μ) + particleInteraction μ κ e φ =
        ∫ u in (0 : ℝ)..s, particleRate ρ e F κ σN φ u := by
  intro μ B
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg
    (fun u hu => h.mass u (Icc_subset_Icc_right hs.2 hu))
  have hu := (h.coordinates he hs hfi).1
  obtain ⟨hp, hb, hd⟩ := hφ.drift_time he h.measurable h.nonneg h.mass h.fisher h.gradient
    hk hs hF hu
  have hi (i : Fin N) := integrable_inner_of_top (hF i) (hφ.grad_top e i)
  have ha : Integrable (movingTest e φ).dt μ := continuous_particle_integrable hφ.time
  have hl : Integrable (fun z => jointLaplacian (fun x => φ (z.1, x)) z.2) μ :=
    continuous_particle_integrable hφ.laplacian
  have hf := integrable_finset_sum univ fun i _ => hi i
  obtain ⟨hat, hai⟩ := particleLaw_integral hs.1 h.measurable h.nonneg ha
  obtain ⟨hlt, hli⟩ := particleLaw_integral hs.1 h.measurable h.nonneg hl
  refine ⟨hp, hb, (ha.add (hl.const_mul σN)).add hf, (hai.add hb).add (hli.const_mul σN), ?_⟩
  dsimp only [regularParticleTest, particleRate]
  dsimp only [movingTest] at ha hat hai
  erw [integral_add (ha.add (hl.const_mul σN)) hf, integral_add ha (hl.const_mul σN),
    integral_const_mul, integral_finset_sum univ (fun i _ => hi i), hat, hlt,
    intervalIntegral.integral_add (hai.add hb) (hli.const_mul σN),
    intervalIntegral.integral_add hai hb, intervalIntegral.integral_const_mul, ← hd]
  simp only [kernelParticleDrift, particleInteraction, movingTest, sum_add_distrib, μ]
  ring

end JabinWang
