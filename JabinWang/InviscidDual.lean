import JabinWang.InviscidEquation

/-!
# The weak inequality on smooth empirical tests

The coefficient of the Laplacian in the test is changed from the
particle diffusivity to minus the reference diffusivity. The cost is
a multiple of the squared gradient. This step permits a subsequent
limit using only the first spatial derivatives of the logarithm.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {φ : ℝ × Cell d → ℝ} {σ τ t L : ℝ}

/-- The consequences of Definition 2 on sums of one-particle tests. -/
structure EmpiricalSolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (τ t : ℝ) : Prop extends EnergyPath ρ w f D τ t where
  equation : EmpiricalEquation ρ e F K τ t
  gradient : DiffusiveGradient ρ w e τ t

noncomputable def dualTest (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (σ τ : ℝ)
    (φ : ℝ × Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) :=
  generator e F K τ φ z + totalDiv f D z -
    (σ + τ) * movingSum N (testLap φ) z -
    (τ * tilt σ τ ^ 2) * movingSum N (testPower e (testGradient φ)) z

namespace EmpiricalSolution

theorem diffusion (h : EmpiricalSolution ρ w e F f K D τ t)
    (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) (he : Orthonormal ℝ e)
    (hφ : Test φ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let ν := particleLaw (jointVolume N d) ρ s
      (-((σ + τ) * ∫ z, movingSum N (testLap φ) z ∂ν)) -
        τ * tilt σ τ ^ 2 * (∫ z, movingSum N (testPower e (testGradient φ)) z ∂ν) ≤
          τ * (totalFisher ρ w s).toReal := by
  rcases hτ.eq_or_lt with hz | ht
  · simp [← hz, hσ hz.symm]
  obtain ⟨u, hu⟩ := h.toEnergyPath.score h.gradient he ht h0
  filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with s hs hst
  haveI := h.toProbabilityData.spacetime_finite hst.2
  obtain ⟨hm, hc, heq⟩ := hs
  have hi := hφ.fisher (particleLaw_time _ ρ s) he hm hc (tilt σ τ)
  rw [heq] at hi
  dsimp only
  rw [← (tilt_eq hσ).1]
  linarith only [mul_le_mul_of_nonneg_left hi ht.le]

theorem test (h : EmpiricalSolution ρ w e F f K D τ t)
    (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hφ : Test φ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let ν := particleLaw (jointVolume N d) ρ s
      Integrable (dualTest e F f K D σ τ φ) ν ∧
      (∫ z, dualTest e F f K D σ τ φ z ∂ν) ≤
        observation ρ (Function.curry φ) s - observation ρ (Function.curry φ) 0 +
        (∫ z, totalDiv f D z ∂ν) + τ * (totalFisher ρ w s).toReal := by
  filter_upwards [h.equation.endpoints h.toProbabilityData hφ, h.diffusion hτ hσ h0 he hφ,
    ae_restrict_mem measurableSet_Icc] with s hs hi hst
  haveI := h.toProbabilityData.spacetime_finite hst.2
  have hd := (totalDiv_integral h.toProbabilityData hst hF hm hb hz).1
  have ht := particleLaw_time (jointVolume N d) ρ s
  have hl := (hφ.lap ht he).1.const_mul (σ + τ)
  have hp := (hφ.power ht e).1.const_mul (τ * tilt σ τ ^ 2)
  refine ⟨((hs.1.add hd).sub hl).sub hp, ?_⟩
  unfold dualTest
  have hj : Integrable (fun z => generator e F K τ φ z + totalDiv f D z)
      (particleLaw (jointVolume N d) ρ s) := hs.1.add hd
  have hj' : Integrable (fun z => generator e F K τ φ z + totalDiv f D z -
      (σ + τ) * movingSum N (testLap φ) z) (particleLaw (jointVolume N d) ρ s) := hj.sub hl
  rw [integral_sub hj' hp, integral_sub hj hl,
    integral_add hs.1 hd, hs.2, integral_const_mul, integral_const_mul]
  dsimp only at hi
  linarith only [hi]

end EmpiricalSolution
end JabinWang.Inviscid
