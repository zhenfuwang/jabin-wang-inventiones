import Checks.TensorSolution
import Checks.GibbsTheorem
import Checks.Uniform.Interaction

/-!
# Solenoidal interactions tangent to a density

Transfer the smooth density into the test at the level of regularized
pair actions. On each active component the derivative of the density
vanishes. The derivative of the product therefore gives exactly the
weighted derivative, and the uniform cancellation applies.
-/

namespace JabinWang.Checks
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s : ℝ}
  {e : Fin d → E} {φ : (Fin N → Cell d) → ℝ}

def TangentialKernel (κ : KernelDistribution d) (p : (Fin N → Cell d) → ℝ) : Prop :=
  ∀ j, (∀ ψ, κ j ψ = 0) ∨ ∀ i x, jointPartial i j p x = 0

theorem TangentialKernel.weighted (h : TangentialKernel κ (ρ s))
    (hp : StationaryDensity (ρ s)) (hφ : JointPeriodicTest φ) (i : Fin N) (j : Fin d) :
    particleAction (particleSlice ρ s) κ j i (fun z => jointPartial i j φ z.2) =
      particleAction (particleSlice (fun _ _ => 1) s) κ j i
        (fun z => jointPartial i j (fun x => ρ s x * φ x) z.2) := by
  unfold particleAction
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  rcases h j with hz | ha
  · simp only [pairRow, regularizedAction, hz, mul_zero, integral_zero]
  have hd (x) : jointPartial i j (fun y => ρ s y * φ y) x = ρ s x * jointPartial i j φ x := by
    have hx : fderiv ℝ (ρ s) x (Pi.single i (Pi.single j 1)) = 0 := ha i x
    simp only [jointPartial, fderiv_fun_mul (hp.test.1.differentiable (by simp) x)
      (hφ.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hx, mul_zero, add_zero]
  unfold pairRow
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun l _ => ?_)
  rw [integral_particleSlice hp.test.1.continuous.measurable (fun x => (hp.positive x).le),
    integral_particleSlice (ρ := fun _ _ => 1) measurable_const (fun _ => zero_le_one)]
  simp only [hd, one_mul, mul_assoc]

theorem TangentialKernel.configuration (h : TangentialKernel κ (ρ s))
    (hp : StationaryDensity (ρ s)) (hφ : JointPeriodicTest φ)
    (hd : DivergenceFreeKernel κ) (hk : NegSobolev κ) (he : Orthonormal ℝ e)
    (F : Cell d → E) :
    kernelConfiguration ρ e F κ φ s = kernelConfiguration ρ e F 0 φ s := by
  have hu := uniform_singular_drift hd hk he (zero_field e) (integrable_const (0 : E))
    (joint_product hp.test hφ) s
  have hz (i : Fin N) (j : Fin d) :
      particleAction (particleSlice ρ s) (0 : KernelDistribution d) j i
        (fun z => jointPartial i j φ z.2) = 0 := by
    unfold particleAction
    simp only [pairRow, regularizedAction, Pi.zero_apply, mul_zero, integral_zero,
      sum_const_zero, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  simp only [kernelConfiguration, kernelParticleDrift, configuration_coordinate he,
    Pi.zero_apply, inner_zero_left, integral_zero, zero_add] at hu
  simp only [kernelConfiguration, kernelParticleDrift, configuration_coordinate he,
    h.weighted hp hφ, hz, sum_const_zero, sum_add_distrib, hu, add_zero]

variable {w : Fin N → ℝ × (Fin N → Cell d) → E} {F : Cell d → E} {f : Cell d → ℝ} {t σ : ℝ}

theorem add_tangential_kernel (hd : DivergenceFreeKernel κ) (hk : NegSobolev κ)
    (he : Orthonormal ℝ e) (hp : ∀ s, StationaryDensity (ρ s))
    (htan : ∀ s, TangentialKernel κ (ρ s)) (h : InteriorEntropySolution ρ w e F f 0 σ t) :
    InteriorEntropySolution ρ w e F f κ σ t := by
  refine ⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.gradient, h.fisher,
    h.current, ?_, ?_⟩
  · intro ψ hψ
    simp_rw [fun s => (htan s).configuration (hp s) (hψ.slice s) hd hk he F]
    exact h.equation ψ hψ
  · filter_upwards [h.dissipation] with s hs
    simpa only [KernelDissipation, hd.particle_divergence,
      DivergenceFreeKernel.zero.particle_divergence] using hs

end JabinWang.Checks
