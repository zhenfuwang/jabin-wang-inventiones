import JabinWang.SkewLift

/-!
# The moving one-particle equation with the skew gradient pairing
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

variable {l : ℝ × Cell d → ℝ}

theorem lift_data (hl : Test l) (e : Fin d → E) (N : ℕ) :
    movingTest e (movingSum N l) = (classicalTest e l).lift N := by
  have ht : (movingTest e (movingSum N l)).dt = ((classicalTest e l).lift N).dt :=
    funext fun z => movingSum_dt N e hl.smooth z.1 z.2
  have hg : (movingTest e (movingSum N l)).grad = ((classicalTest e l).lift N).grad :=
    funext fun i => funext fun z => movingSum_grad N e hl.smooth z.1 z.2 i
  exact congrArg₂ (fun a b => TestData.mk ((classicalTest e l).lift N).value a b) ht hg

set_option maxHeartbeats 600000 in
theorem regular_lift (hl : Test l) (he : Orthonormal ℝ e) (hi : ParticleCurrent q F s)
    [IsFiniteMeasure (particleLaw (base N d) q s)] (κ : KernelDistribution d) (τ : ℝ) :
    let μ := particleLaw (base N d) q s
    let S := (classicalTest e l).lift N
    let φ := movingSum N l
    (∫ z, regularParticleTest e F τ φ z ∂μ) + particleInteraction μ κ e φ =
      (∫ z, S.dt z ∂μ) + kernelParticleDrift μ F κ e S +
        τ * testTrace μ ((torusTests N e).hessian S) := by
  intro μ S φ
  have hφ := hl.moving N
  have ha : Integrable (movingTest e φ).dt μ := continuous_particle_integrable hφ.time
  have hb : Integrable (fun z => jointLaplacian (fun x => φ (z.1,x)) z.2) μ :=
    continuous_particle_integrable hφ.laplacian
  have hf (i : Fin N) : Integrable (fun z => ⟪F (z.2 i),(movingTest e φ).grad i z⟫) μ :=
    integrable_inner_of_top (hi i) (hφ.grad_top e i)
  have hg := integrable_finset_sum univ fun i _ => hf i
  have hu : movingTest e φ = S := lift_data hl e N
  have ht : (∫ z, jointLaplacian (fun x => φ (z.1,x)) z.2 ∂μ) =
      testTrace μ ((torusTests N e).hessian S) := trace_lift hl he
  change (∫ z, (movingTest e φ).dt z + τ * jointLaplacian (fun x => φ (z.1,x)) z.2 +
    ∑ i, ⟪F (z.2 i),(movingTest e φ).grad i z⟫ ∂μ) + _ = _
  erw [integral_add (ha.add (hb.const_mul τ)) hg,integral_add ha (hb.const_mul τ),
    integral_const_mul,integral_finset_sum univ (fun i _ => hf i),ht]
  simp only [kernelParticleDrift,particleInteraction,hu,sum_add_distrib]
  ring

theorem EquationAt.lift (h : EquationAt A q w e F κ τ s) (hl : Test l)
    (he : Orthonormal ℝ e) (hi : ParticleCurrent q F s)
    [IsFiniteMeasure (particleLaw (base N d) q s)] :
    let μ := particleLaw (base N d) q s
    let S := (classicalTest e l).lift N
    weakPairing (base N d) (q s) (S.value s) - weakPairing (base N d) (q 0) (S.value 0) =
      (∫ z, S.dt z ∂μ) + kernelParticleDrift μ F κ e S +
        τ * testTrace μ ((torusTests N e).hessian S) +
          gradientAction w e (A.flux 0 (testGradient l)) s := by
  have heq := (h _ (hl.moving N)).2.2.2
  rw [regular_lift hl he hi κ τ,current_lift A hl] at heq
  exact (eq_sub_iff_add_eq.mpr heq).symm

end Skew

end

end JabinWang
