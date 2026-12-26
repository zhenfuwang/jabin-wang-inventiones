import JabinWang.CompactDrift
import JabinWang.ParticleVersion

/-!
# Equation (6) with a single space-time test

The regular part is one Lebesgue integral against the particle law.
Each singular component is a regularization limit with the same test
gradient. Finiteness of the regular integral on joint tests will imply
the local current condition.
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ContDiff RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The time derivative, diffusion and external advection in (6). -/
noncomputable def regularParticleTest (e : Fin d → E) (F : Cell d → E) (σN : ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  deriv (fun s => φ (s, z.2)) z.1 + σN * jointLaplacian (fun x => φ (z.1, x)) z.2 +
    ∑ i, ⟪F (z.2 i), (movingTest e φ).grad i z⟫

/-- Action of the interaction term on the space-time test. -/
noncomputable def particleInteraction (μ : Measure (ℝ × (Fin N → Cell d)))
    (κ : KernelDistribution d) (e : Fin d → E) (φ : ℝ × (Fin N → Cell d) → ℝ) : ℝ :=
  ∑ i, ∑ j, particleAction μ κ j i (fun z => ⟪(movingTest e φ).grad i z, e j⟫)

/-- The weak Liouville equation with initial law. No separate current,
time-slice equation or time integrability of the drift is required. -/
def CompactParticleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d) (σN t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m ρ t
  ∀ φ, MovingConfiguration φ → CompactTime t φ →
    Integrable (regularParticleTest e F σN φ) μ ∧
    (∫ z, regularParticleTest e F σN φ z ∂μ) + particleInteraction μ κ e φ +
      (∫ x, ρ 0 x * φ (0, x) ∂m) = 0

variable {ρ p : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {t σN K : ℝ}
  {φ : ℝ × (Fin N → Cell d) → ℝ} {η : ℝ → ℝ}

theorem CompactParticleEquation.congr (h : CompactParticleEquation ρ e F κ σN t)
    (hv : ParticleVersion ρ p t) : CompactParticleEquation p e F κ σN t := by
  intro ψ hψ hc
  let m := Measure.pi fun _ : Fin N => torusVolume d
  have he : (∫ x, p 0 x * ψ (0, x) ∂m) = ∫ x, ρ 0 x * ψ (0, x) ∂m :=
    integral_congr_ae (hv.initial.symm.mul (ae_eq_refl _))
  rw [← hv.law le_rfl, show (∫ x, p 0 x * ψ (0, x) ∂Measure.pi fun _ => torusVolume d) = _ from he]
  exact h ψ hψ hc

theorem MovingConfiguration.mul_time (h : MovingConfiguration φ) (hη : ContDiff ℝ ∞ η) :
    MovingConfiguration (fun z => φ z * η z.1) :=
  ⟨h.smooth.mul (hη.comp contDiff_fst), fun s a x => congrArg (· * η s) (h.periodic s a x)⟩

theorem jointPartial_mul_const {ψ : (Fin N → Cell d) → ℝ} (hψ : JointPeriodicTest ψ)
    (a : ℝ) (i j) :
    jointPartial i j (fun x => ψ x * a) = fun x => jointPartial i j ψ x * a := by
  funext x
  rw [jointPartial, fderiv_mul_const (hψ.1.differentiable (by simp) x),
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem configuration_grad_mul_const {ψ : (Fin N → Cell d) → ℝ} (hψ : JointPeriodicTest ψ)
    (e : Fin d → E) (a : ℝ) (i z) :
    (configurationTest e (fun x => ψ x * a)).grad i z = a • (configurationTest e ψ).grad i z := by
  change (∑ j, jointPartial i j (fun x => ψ x * a) z.2 • e j) =
    a • ∑ j, jointPartial i j ψ z.2 • e j
  simp only [jointPartial_mul_const hψ, smul_sum, smul_smul, mul_comm a]

theorem jointLaplacian_mul_const {ψ : (Fin N → Cell d) → ℝ} (hψ : JointPeriodicTest ψ)
    (a : ℝ) (x) : jointLaplacian (fun y => ψ y * a) x = jointLaplacian ψ x * a := by
  change (∑ i, ∑ j, jointPartial i j (jointPartial i j (fun y => ψ y * a)) x) =
    (∑ i, ∑ j, jointPartial i j (jointPartial i j ψ) x) * a
  simp only [jointPartial_mul_const hψ, fun i j => jointPartial_mul_const (partial_joint hψ i j),
    sum_mul]

/-- The external current can be read off from finiteness of the
regular term by subtracting the time derivative and the Laplacian. -/
theorem CompactParticleEquation.current (h : CompactParticleEquation ρ e F κ σN t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    InteriorCurrent ρ F e t := by
  intro ψ hψ η hη
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
  haveI : IsFiniteMeasure μ := particleLaw_finite hm hp hmass
  let g := fun z : ℝ × (Fin N → Cell d) => ψ z.2
  let φ := fun z => g z * η z.1
  have hg : MovingConfiguration g := ⟨hψ.1.comp contDiff_snd, fun _ => hψ.2.1⟩
  have hφ := hg.mul_time hη.smooth
  have ht : Integrable (fun z => deriv (fun s => φ (s, z.2)) z.1 +
      σN * jointLaplacian (fun x => φ (z.1, x)) z.2) μ :=
    continuous_particle_integrable (hφ.time.add (continuous_const.mul hφ.laplacian))
  have hi : Integrable (fun z => (∑ i, ⟪F (z.2 i), (configurationTest e ψ).grad i z⟫) * η z.1)
      μ := by
    refine (((h _ hφ (hη.product g)).1).sub ht).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, regularParticleTest, add_sub_cancel_left, movingTest, φ, g,
      configuration_grad_mul_const hψ, real_inner_smul_right, sum_mul, mul_comm (η _)]
  have hw : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    hm.ennreal_ofReal
  simpa only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi

/-- The instantaneous rate in the particle equation, including the
variation of the test itself. -/
noncomputable def particleRate (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d) (σN : ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (s : ℝ) : ℝ :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  (∫ x, ρ s x * deriv (fun q => φ (q, x)) s ∂m) +
    kernelConfiguration ρ e F κ (fun x => φ (s, x)) s +
    σN * (∫ x, ρ s x * jointLaplacian (fun y => φ (s, y)) x ∂m)

theorem ParticleTestingData.rate (h : ParticleTestingData ρ w e F t)
    (ht : 0 < t) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
    Integrable (regularParticleTest e F σN φ) μ ∧
      IntervalIntegrable (particleRate ρ e F κ σN φ) volume 0 t ∧
      (∫ z, regularParticleTest e F σN φ z ∂μ) + particleInteraction μ κ e φ =
        ∫ s in (0 : ℝ)..t, particleRate ρ e F κ σN φ s := by
  intro μ
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg h.mass
  obtain ⟨hi, _, hb, hd⟩ := h.compact_drift ht he hn hF hk hφ hc
  have ha : Integrable (movingTest e φ).dt μ := continuous_particle_integrable hφ.time
  have hl : Integrable (fun z => jointLaplacian (fun x => φ (z.1, x)) z.2) μ :=
    continuous_particle_integrable hφ.laplacian
  have hf := integrable_finset_sum univ fun i _ => hi i
  obtain ⟨hat, hai⟩ := particleLaw_integral ht.le h.measurable h.nonneg ha
  obtain ⟨hlt, hli⟩ := particleLaw_integral ht.le h.measurable h.nonneg hl
  refine ⟨(ha.add (hl.const_mul σN)).add hf, (hai.add hb).add (hli.const_mul σN), ?_⟩
  dsimp only [regularParticleTest, particleRate]
  dsimp only [movingTest] at ha hat hai
  erw [integral_add (ha.add (hl.const_mul σN)) hf, integral_add ha (hl.const_mul σN),
    integral_const_mul, integral_finset_sum univ (fun i _ => hi i), hat, hlt,
    intervalIntegral.integral_add (hai.add hb) (hli.const_mul σN),
    intervalIntegral.integral_add hai hb, intervalIntegral.integral_const_mul, ← hd]
  simp only [kernelParticleDrift, particleInteraction, movingTest, sum_add_distrib, μ]
  ring

end JabinWang
