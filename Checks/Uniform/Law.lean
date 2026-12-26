import Checks.Uniform.Partial
import Checks.Uniform.Drift
import Checks.Uniform.Time
import Checks.Particles
import Checks.Drift.Shear
import JabinWang.Theorem1Particle

/-!
# Stationary uniform particles in a divergence-free field

The interaction is zero. We verify the joint space-time equation and
the entropy inequality for every particle count. In particular the
external velocity can be an unbounded shear with no second moment.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {t : ℝ}

/-- The uniform law is stationary under diffusion and divergence-free
transport with zero interaction. -/
theorem uniform_equation (N : ℕ) (ht : 0 ≤ t) (σN : ℝ)
    (hF : BoundedDivergence F 0 e) (hi : Integrable F (torusVolume d)) :
    SpaceTimeParticleEquation (N := N) (fun _ _ => 1) e F 0 σN t := by
  intro φ hφ hp b₀ b g
  have hs (s : ℝ) : JointPeriodicTest (fun x => φ (s, x)) :=
    joint_of_periodic (hφ.comp (contDiff_const.prodMk contDiff_id)) (hp s)
  have hb (s : ℝ) : b s = 0 := uniform_drift hF hi (hs s) s
  refine ⟨?_, fun η hη he => ?_⟩
  · rw [show b = fun _ => 0 from funext hb]
    exact intervalIntegrable_const
  · have htime := uniform_time ht hφ hη he
    dsimp only [b₀, g]
    simp only [hb, one_mul, fun s => integral_jointLaplacian (hs s), mul_zero, add_zero]
    exact htime

theorem uniform_entropy_solution (N : ℕ) (ht : 0 ≤ t) (σN : ℝ)
    (hF : BoundedDivergence F 0 e) (hi : Integrable F (torusVolume d)) :
    SpaceTimeEntropySolution (N := N) (fun _ _ => 1) 0 e F 0 0 σN t := by
  let R : ReferenceEquation (Cell d) E := ⟨0, 0, 0, 0, fun _ => F⟩
  have hcur := uniform_testedCurrent (N := N) (R := R) e t (fun _ _ => rfl)
    hF.distributional.externalField.measurable hi.norm
  refine ⟨⟨measurable_const, fun _ _ => zero_le_one, by simp, by simp, by simp,
    ?_, ?_, hcur, ?_⟩, uniform_equation N ht σN hF hi⟩
  · filter_upwards with s
    intro i j φ hφ
    simpa [jointPartial] using integral_jointPartial hφ i j
  · filter_upwards with s
    exact ⟨fun _ => aestronglyMeasurable_const, by simp, by simp⟩
  · filter_upwards with s
    simp [KernelDissipation, logPairing, liftSum, zero_particle_divergence]

/-- A concrete entropy solution whose external velocity is outside L². -/
theorem singularShear_solution (N : ℕ) (ht : 0 ≤ t) (σN : ℝ) :
    SpaceTimeEntropySolution (N := N) (fun _ _ => 1) 0 shearBasis
      (shearField singularProfile) 0 0 σN t := by
  have hF := (singularShear_current N).1
  apply uniform_entropy_solution N ht σN hF
  apply (integrable_norm_iff hF.distributional.externalField.measurable.aestronglyMeasurable).mp
  simp only [shearField_norm]
  exact singularProfile_cell_integrable.norm

end JabinWang.Checks
