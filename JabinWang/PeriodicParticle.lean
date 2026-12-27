import JabinWang.PeriodicEquation
import JabinWang.ReversibleTesting
import JabinWang.Proposition1

/-!
# From the distributional particle action to the smooth drift equation
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × Config N d → E} {e : Fin d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B θ : ℝ}

theorem action [IsFiniteMeasure (particleLaw (base N d) ρ t)]
    (hk : KernelSplit κ 0 K B) (he : Orthonormal ℝ e)
    (hb : ∀ a, JointPeriodicTest (b a))
    (hr : ∀ (i : Fin N) (j : Fin d) x, b (i,j) x = particleRow (K j) i (0,x))
    (hf : JointPeriodicTest φ) :
    let m := particleLaw (base N d) ρ t
    particleInteraction m κ e (fun z => φ z.2) = ∫ z, transport b φ z.2 ∂m := by
  intro m
  have ha : RelativeAC m := fun i l hil => relative_ae_particleLaw ρ t i l hil
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => b (i,j) z.2 * jointPartial i j φ z.2) m :=
    continuous_particle_integrable
      (((hb (i,j)).mul (partial_joint hf i j)).1.continuous.comp continuous_snd)
  simp only [particleInteraction, movingTest, configuration_partial he,
    transport, Fintype.sum_prod_type,grad]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hκ (ψ) (hψ : PeriodicTest ψ) : κ j ψ = ∫ x, K j x * ψ x ∂torusVolume d := by
    simpa using hk.action j ψ hψ
  have hu : Integrable (fun z => jointPartial i j φ z.2) m :=
    continuous_particle_integrable ((partial_joint hf i j).1.continuous.comp continuous_snd)
  rw [particleAction_of_function hκ (hk.vector_meas j) (hk.vector_per j)
    (hk.vector_bound j) ha i hu, pairRow_eq i hu (hk.vector_meas j)
      (hk.vector_bound j) (hk.vector_zero j)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [hr, show particleRow (K j) i (0,z.2) = particleRow (K j) i z from rfl]
  ring

/-- The prefix identity and the continuous representative in Proposition 1
supply the time traces at both endpoints. -/
theorem of_particles (hT : 0 < T) (hk : KernelSplit κ 0 K B) (he : Orthonormal ℝ e)
    (hb : ∀ a, JointPeriodicTest (b a))
    (hr : ∀ (i : Fin N) (j : Fin d) x, b (i,j) x = particleRow (K j) i (0,x))
    (hp : Proposition1Solution p ρ w e 0 0 κ θ σ T) : Equation ρ b σ T := by
  refine ⟨hb, fun _ _ => hp.measurable.of_uncurry_left, fun t _ => hp.nonneg t, hp.mass,
    hp.limit.jointTraceContinuous hT, fun φ hf t ht => ?_⟩
  let m := particleLaw (base N d) ρ t
  haveI : IsFiniteMeasure m := particleLaw_finite hp.measurable hp.nonneg
    (fun q hq => hp.mass q (Icc_subset_Icc_right ht.2 hq))
  have ha := (hp.equation_at t ht _ (static_configuration hf)).2.2
  rw [action hk he hb hr hf] at ha
  simp only [regularParticleTest, deriv_const', Pi.zero_apply, inner_zero_left,
    Finset.sum_const_zero, add_zero, zero_add] at ha
  have hi : Integrable (fun z => σ * jointLaplacian φ z.2) m :=
    continuous_particle_integrable (continuous_const.mul
      ((lap_test hf).1.continuous.comp continuous_snd))
  have hj : Integrable (fun z => transport b φ z.2) m := continuous_particle_integrable
    ((transport_test hb hf).1.continuous.comp continuous_snd)
  have hu := (particleLaw_integral ht.1 hp.measurable hp.nonneg (hi.add hj)).1
  have hv := (integral_add hi hj).symm.trans hu
  exact ha.symm.trans ((add_comm _ _).trans (congrArg (_ + ·) hv))

theorem of_reversible (hT : 0 < T) (hu : ReversibleInteraction κ K ψ B)
    (he : Orthonormal ℝ e) (hp : Proposition1Solution p ρ w e 0 0 κ θ σ T) :
    Equation ρ (fun a => grad a ψ) σ T :=
  of_particles hT hu.split he (grad_test hu.test) hu.gradient hp

end PeriodicFlow

end JabinWang
