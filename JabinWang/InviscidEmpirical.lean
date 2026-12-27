import JabinWang.InviscidCutoff
import JabinWang.InviscidLift
import JabinWang.InviscidDual

/-!
# From the joint equation to empirical observables

The gradient and its measurability are used only in the diffusive
case. The entropy inequality and compact weak tests have the same
time conventions as Definition 2.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t : ℝ}

theorem JointEquation.empirical (h : JointEquation ρ e F K τ t)
    (hp : ProbabilityData ρ t) (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hz : ∀ j, K j 0 = 0) :
    EmpiricalEquation ρ e F K τ t := by
  intro φ hφ
  rw [← hφ.generator_eq he hz F τ N]
  exact ⟨fun _ hs => h.integrable_prefix (hφ.moving N) (invariant_sum N φ) hs,
    h.balance hp ht (hφ.moving N) (invariant_sum N φ)⟩

structure JointSolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (τ t : ℝ) : Prop extends EnergyPath ρ w f D τ t where
  equation : JointEquation ρ e F K τ t
  gradient : DiffusiveGradient ρ w e τ t

theorem JointSolution.empirical (h : JointSolution ρ w e F f K D τ t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hz : ∀ j, K j 0 = 0) :
    EmpiricalSolution ρ w e F f K D τ t :=
  ⟨h.toEnergyPath, h.equation.empirical h.toProbabilityData ht he hz, h.gradient⟩

theorem JointSolution.of_function (he : Orthonormal ℝ e)
    (h : FunctionEntropySolution ρ w e F f K D τ t) :
    JointSolution ρ w e F f K D τ t :=
  ⟨⟨h.toProbabilityData, h.dissipation⟩, joint_of_function he h.equation,
    fun _ => ⟨h.gradient, h.measurableGradient⟩⟩

end JabinWang.Inviscid
