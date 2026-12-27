import JabinWang.InviscidTests
import JabinWang.DelortPair
import JabinWang.InteriorTime

/-!
# Empirical observables in the particle equation

Each test is a sum of a single periodic function over the particles.
The velocity sum is taken inside the integral. For odd velocities it
is exactly the symmetrized expression with a difference of gradients.
Only the restriction of (6) to these observables is used here.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {K : Fin d → Cell d → ℝ} {φ : ℝ × Cell d → ℝ} {τ t : ℝ}

noncomputable def timeDerivative (φ : ℝ × Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  fderiv ℝ φ z (1, 0)

noncomputable def transport (e : Fin d → E) (F : Cell d → E)
    (φ : ℝ × Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  timeDerivative φ z + ⟪F z.2, gradientVector e (testGradient φ) z⟫

noncomputable def generator (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ : ℝ) (φ : ℝ × Cell d → ℝ)
    (z : ℝ × (Fin N → Cell d)) : ℝ :=
  movingSum N (transport e F φ) z +
    meanInteraction (pairField K 0 (testGradient φ z.1)) z.2 +
    τ * movingSum N (testLap φ) z

/-- Tests of (6) with a smooth time cutoff supported before T.
Integrability is local in time up to, and including, the initial time. -/
def EmpiricalEquation (ρ : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E)
    (F : Cell d → E) (K : Fin d → Cell d → ℝ) (τ t : ℝ) : Prop :=
  ∀ φ, Test φ →
    (∀ s ∈ Ioo 0 t, Integrable (generator e F K τ φ) (particleLaw (jointVolume N d) ρ s)) ∧
    InteriorBalance (observation ρ (Function.curry φ))
      (fun s => ∫ x, ρ s x * generator e F K τ φ (s, x) ∂jointVolume N d) t

theorem Test.observation_integrable (h : Test φ) (hp : ProbabilityData ρ t)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    IntervalIntegrable (observation ρ (Function.curry φ)) volume 0 s := by
  haveI := hp.spacetime_finite hs.2
  have hi : Integrable (movingSum N φ) (particleLaw (jointVolume N d) ρ s) :=
    integrable_finset_sum _ fun i _ =>
      (h.top (particleLaw_time _ ρ s) i).integrable le_top
  exact (hp.spacetime_integral hs hi).2

theorem EmpiricalEquation.endpoints (h : EmpiricalEquation ρ e F K τ t)
    (hp : ProbabilityData ρ t) (hφ : Test φ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let ν := particleLaw (jointVolume N d) ρ s
      Integrable (generator e F K τ φ) ν ∧
      (∫ z, generator e F K τ φ z ∂ν) =
        observation ρ (Function.curry φ) s - observation ρ (Function.curry φ) 0 := by
  obtain ⟨hi, hb⟩ := h φ hφ
  apply ae_Icc_of_interior
  intro u hu
  have hu' := Ioo_subset_Icc_self hu
  have ht := hb.endpoints hu.1.le hu.2 (hφ.observation_integrable hp hu')
    (hp.spacetime_integral hu' (hi u hu)).2
  filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with s hs hsu
  have hs' := Icc_subset_Icc_right hu.2.le hsu
  have hj := (hi u hu).mono_measure (particleLaw_mono _ ρ hsu.2)
  exact ⟨hj, (hp.spacetime_integral hs' hj).1.trans hs.symm⟩

end JabinWang.Inviscid
