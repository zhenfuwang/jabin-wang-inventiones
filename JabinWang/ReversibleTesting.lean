import JabinWang.ReversibleInteraction

/-!
# Testing the particle equation with a time-dependent multiple of the potential
-/

namespace JabinWang

open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

namespace ReversibleInteraction
variable [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]

theorem interaction (h : ReversibleInteraction κ K U B) (he : Orthonormal ℝ e)
    {η : ℝ → ℝ} (hη : Continuous η) :
    let m := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    particleInteraction m κ e (fun z => U z.2 * η z.1) =
      ∫ z, forceSquare U z.2 * η z.1 ∂m := by
  intro m
  have ha : RelativeAC m := fun i l hil => relative_ae_particleLaw ρ s i l hil
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => (jointPartial i j U z.2)^2 * η z.1) m :=
    continuous_particle_integrable
      ((((partial_joint h.test i j).1.continuous.comp continuous_snd).pow 2).mul
        (hη.comp continuous_fst))
  simp only [particleInteraction, movingTest, configuration_partial he,
    jointPartial_mul_const h.test, forceSquare, sum_mul]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i)]
  refine sum_congr rfl fun j _ => ?_
  have hk (φ) (hφ : PeriodicTest φ) :
      κ j φ = ∫ x, K j x * φ x ∂torusVolume d := by
    simpa using h.split.action j φ hφ
  have hb : Integrable (fun z => jointPartial i j U z.2 * η z.1) m :=
    continuous_particle_integrable
      (((partial_joint h.test i j).1.continuous.comp continuous_snd).mul (hη.comp continuous_fst))
  rw [particleAction_of_function hk (h.split.vector_meas j) (h.split.vector_per j)
    (h.split.vector_bound j) ha i hb, pairRow_eq i hb (h.split.vector_meas j)
      (h.split.vector_bound j) (h.split.vector_zero j)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [h.gradient, show particleRow (K j) i (0,z.2) = particleRow (K j) i z from rfl]
  ring

theorem equation (h : ReversibleInteraction κ K U B) (he : Orthonormal ℝ e)
    (hq : ParticleEquationAt ρ ρ e 0 κ σ s) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    let m := Measure.pi fun _ => torusVolume d
    let M := particleLaw m ρ s
    (∫ z, U z.2 * deriv η z.1 + σ * (jointLaplacian U z.2 * η z.1) ∂M) +
      (∫ z, forceSquare U z.2 * η z.1 ∂M) +
      (∫ x, ρ 0 x * U x ∂m) * η 0 = (∫ x, ρ s x * U x ∂m) * η s := by
  intro m M
  have ha := (hq _ ((static_configuration h.test).mul_time hη)).2.2
  rw [h.interaction he hη.continuous] at ha
  simpa only [regularParticleTest, Pi.zero_apply, inner_zero_left, sum_const_zero,
    add_zero, jointLaplacian_mul_const h.test, deriv_const_mul_field, ← mul_assoc,
    integral_mul_const] using ha

theorem stationary_test (h : ReversibleInteraction κ K U B) (he : Orthonormal ℝ e)
    (hq : ParticleEquationAt ρ ρ e 0 κ σ s) :
    let m := Measure.pi fun _ => torusVolume d
    let M := particleLaw m ρ s
    σ * (∫ z, jointLaplacian U z.2 ∂M) + (∫ z, forceSquare U z.2 ∂M) +
      (∫ x, ρ 0 x * U x ∂m) = ∫ x, ρ s x * U x ∂m := by
  simpa only [deriv_const', Pi.zero_apply, mul_zero, mul_one, zero_add, integral_const_mul] using
    h.equation he hq (η := fun _ => 1) contDiff_const

end ReversibleInteraction

end JabinWang
