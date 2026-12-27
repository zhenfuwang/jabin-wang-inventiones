import JabinWang.DelortExchange
import JabinWang.InviscidEmpirical

/-!
# The compact weak equation with antisymmetrized products

Every joint test is allowed. The interaction is evaluated by
transposing each pair inside the integrand. Absolute integrability
of the individual ordinary products is needed only for agreement
with the ordinary formulation.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t A : ℝ}

def DelortEquation (ρ : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ t : ℝ) : Prop :=
  let μ := particleLaw (jointVolume N d) ρ t
  ∀ φ, MovingConfiguration φ → CompactTime t φ →
    Integrable (regularParticleTest e F τ φ) μ ∧
    (∫ z, regularParticleTest e F τ φ z ∂μ) + (∫ z, delortDrift K φ z ∂μ) +
      (∫ x, ρ 0 x * φ (0, x) ∂jointVolume N d) = 0

theorem DelortEquation.joint (h : DelortEquation ρ e F K τ t) (hp : ProbabilityData ρ t)
    (ho : OddVelocity K A) (hm : ∀ j, Measurable (K j)) :
    JointEquation ρ e F K τ t := by
  intro φ hφ hv hc
  obtain ⟨hi, he⟩ := h φ hφ hc
  have hj := ho.delort_integrable hm hp hφ
  rw [ho.delort_eq hφ hv] at hj he
  refine ⟨hi, hj, ?_⟩
  rw [← integral_add hi hj] at he
  exact he

theorem function_iff_delort (hp : ProbabilityData ρ t) (hx : ExchangeableOn ρ t)
    (he : Orthonormal ℝ e) (ho : OddVelocity K A)
    (hi : FunctionInteractionIntegrable (particleLaw (jointVolume N d) ρ t) K e t) :
    FunctionParticleEquation ρ e F K τ t ↔ DelortEquation ρ e F K τ t := by
  let μ := particleLaw (jointVolume N d) ρ t
  have hpair (φ) (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :
      (∫ z, delortDrift K φ z ∂μ) = functionInteraction μ K e φ := by
    have hj := hi φ hφ hc
    refine (ho.integral_drift (swap_preserves hp hx) ?_).trans (jointDrift_integral he hj).2
    intro i l j
    by_cases hil : i = l
    · subst l
      refine (integrable_zero _ _ μ).congr (ae_of_all _ fun z => ?_)
      simp [ordinaryPair, ho.zero]
    refine (hj i j l hil).congr (ae_of_all _ fun z => ?_)
    simp [ordinaryPair, particlePartial, movingTest, configurationTest, jointPartial, sum_inner,
      real_inner_smul_left, orthonormal_iff_ite.mp he]
  constructor
  · intro h φ hφ hc
    rw [hpair φ hφ hc]
    exact h.2 φ hφ hc
  · intro h
    refine ⟨hi, fun φ hφ hc => ?_⟩
    have hh := h φ hφ hc
    rw [hpair φ hφ hc] at hh
    exact hh

structure DelortSolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (τ t : ℝ) : Prop extends EnergyPath ρ w f D τ t where
  equation : DelortEquation ρ e F K τ t
  gradient : DiffusiveGradient ρ w e τ t

theorem DelortSolution.joint (h : DelortSolution ρ w e F f K D τ t)
    (ho : OddVelocity K A) (hm : ∀ j, Measurable (K j)) :
    JointSolution ρ w e F f K D τ t :=
  ⟨h.toEnergyPath, h.equation.joint h.toProbabilityData ho hm, h.gradient⟩

theorem DelortSolution.of_function (h : FunctionEntropySolution ρ w e F f K D τ t)
    (hx : ExchangeableOn ρ t) (he : Orthonormal ℝ e) (ho : OddVelocity K A) :
    DelortSolution ρ w e F f K D τ t :=
  ⟨⟨h.toProbabilityData, h.dissipation⟩,
    (function_iff_delort h.toProbabilityData hx he ho h.equation.1).mp h.equation,
    fun _ => ⟨h.gradient, h.measurableGradient⟩⟩

end JabinWang.Inviscid
