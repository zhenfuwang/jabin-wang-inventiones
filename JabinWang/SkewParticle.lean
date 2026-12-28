import JabinWang.SkewCurrent

/-!
# Compact tests and entropy solutions for the distributional external velocity
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

/-- The term from the skew potential is paired with the weak spatial
gradient of the density. The ordinary drift still acts on the law. -/
def ParticleEquation (A : Potential d) (ρ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E)
    (F : Cell d → E) (κ : KernelDistribution d) (τ T : ℝ) : Prop :=
  let μ := particleLaw (base N d) ρ T
  ∀ φ, MovingConfiguration φ → CompactTime T φ →
    Integrable (regularParticleTest e F τ φ) μ ∧
    (∀ i j, Integrable (entry A w e φ i j) (region N d T)) ∧
    (∫ z, regularParticleTest e F τ φ z ∂μ) + particleInteraction μ κ e φ +
      current A w e φ T + (∫ x, ρ 0 x * φ (0,x) ∂base N d) = 0

/-- The entropy inequality keeps the original external divergence. -/
structure Solution (A : Potential d) (ρ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop
    extends ProbabilityData ρ T where
  equation : ParticleEquation A ρ w e F κ τ T
  gradient : DistributionGradient ρ w e T
  measurableGradient : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i, AEStronglyMeasurable (w i)
    (region N d s)
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 T), ExtendedDissipation ρ w f κ τ s

theorem ParticleEquation.congr (h : ParticleEquation A ρ w e F κ τ T)
    (hv : ParticleVersion ρ q T) : ParticleEquation A q w e F κ τ T := by
  intro ψ hψ hc
  have he : (∫ x, q 0 x * ψ (0,x) ∂base N d) = ∫ x, ρ 0 x * ψ (0,x) ∂base N d :=
    integral_congr_ae (hv.initial.symm.mul (ae_eq_refl _))
  rw [← hv.law le_rfl,he]
  exact h ψ hψ hc

theorem Solution.congr (h : Solution A ρ w e F f κ τ T)
    (hv : ParticleVersion ρ q T) : Solution A q w e F f κ τ T := by
  refine ⟨h.toProbabilityData.congr hv,h.equation.congr hv,h.gradient.congr hv,
    h.measurableGradient,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,hv.agree,h.dissipation] with s hs he hd
  exact (hv.extendedDissipation hs.2 he).mp hd

theorem entry_zero (φ : SpaceTime N d → ℝ) (i : Fin N) (j : Fin d) :
    entry 0 w e φ i j = fun _ => 0 := by
  funext z
  have he (k) : (0 : Potential d).coeff j k (z.2 i) = 0 := rfl
  simp [entry,rotated,he]

theorem zero_particle_iff :
    ParticleEquation 0 ρ w e F κ τ T ↔ CompactParticleEquation ρ e F κ τ T := by
  simp only [ParticleEquation,entry_zero,integrable_zero,implies_true,true_and,current,
    integral_zero,sum_const_zero,add_zero]
  rfl

theorem zero_solution_iff :
    Solution 0 ρ w e F f κ τ T ↔ CompactEntropySolution ρ w e F f κ τ T := by
  constructor
  · intro h
    exact ⟨h.toProbabilityData,zero_particle_iff.mp h.equation,h.gradient,
      h.measurableGradient,h.dissipation⟩
  intro h
  exact ⟨h.toProbabilityData,zero_particle_iff.mpr h.equation,h.gradient,
    h.measurableGradient,h.dissipation⟩

theorem tangent_solution
    (hi : ∀ φ, MovingConfiguration φ → CompactTime T φ →
      ∀ i j, Integrable (entry A w e φ i j) (region N d T))
    (hz : ∀ φ, MovingConfiguration φ → CompactTime T φ → current A w e φ T = 0) :
    Solution A ρ w e F f κ τ T ↔ CompactEntropySolution ρ w e F f κ τ T := by
  constructor
  · intro h
    refine ⟨h.toProbabilityData,?_,h.gradient,h.measurableGradient,h.dissipation⟩
    intro ψ hψ hc
    obtain ⟨hu,_,he⟩ := h.equation ψ hψ hc
    exact ⟨hu,by simpa only [hz ψ hψ hc,add_zero] using he⟩
  intro h
  refine ⟨h.toProbabilityData,?_,h.gradient,h.measurableGradient,h.dissipation⟩
  intro ψ hψ hc
  obtain ⟨hu,he⟩ := h.equation ψ hψ hc
  exact ⟨hu,hi ψ hψ hc,by simpa only [hz ψ hψ hc,add_zero] using he⟩

theorem flat_iff :
    Solution A ρ 0 e F f κ τ T ↔ CompactEntropySolution ρ 0 e F f κ τ T := by
  have hz (φ : SpaceTime N d → ℝ) (i : Fin N) (j : Fin d) :
      entry A 0 e φ i j = fun _ => 0 := by
    funext z
    simp [entry]
  apply tangent_solution
  · intros
    simp only [hz,integrable_zero]
  · intros
    simp only [current,hz,integral_zero,sum_const_zero]

/-- The external current can be read off from finiteness of the
regular term by subtracting the time derivative and the Laplacian. -/
theorem ParticleEquation.current (h : ParticleEquation A ρ w e F κ τ T)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 T, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    InteriorCurrent ρ F e T := by
  intro ψ hψ η hη
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ T
  haveI : IsFiniteMeasure μ := particleLaw_finite hm hp hmass
  let g := fun z : ℝ × (Fin N → Cell d) => ψ z.2
  let φ := fun z => g z * η z.1
  have hg : MovingConfiguration g := ⟨hψ.1.comp contDiff_snd, fun _ => hψ.2.1⟩
  have hφ := hg.mul_time hη.smooth
  have ht : Integrable (fun z => deriv (fun s => φ (s, z.2)) z.1 +
      τ * jointLaplacian (fun x => φ (z.1, x)) z.2) μ :=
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

end Skew

end

end JabinWang
