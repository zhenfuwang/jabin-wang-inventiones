import JabinWang.InviscidSmoothParts
import JabinWang.InviscidIntegralLimit

/-!
# Weak heat operators in the empirical inequality

With diffusion we pass the Laplacian onto the particle gradient.
At zero viscosity the time derivative alone suffices, even if the
particles have no spatial regularity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {s t C σ : ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {a b : ℝ × Cell d → ℝ}
  {φ : ℕ → ℝ × Cell d → ℝ}

structure WeakHeat (σ : ℝ) (g : ℝ → Fin d → Cell d → ℝ) (a b : ℝ × Cell d → ℝ)
    (C t : ℝ) : Prop where
  path : DivergencePath (fun q j x => σ * g q j x) (fun z => a z - b z) (|σ| * C) t
  zero : σ = 0 → a =ᵐ[cellSlab d t] b

theorem gradientAction_mul (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (σ : ℝ) (g : ℝ → Fin d → Cell d → ℝ) (s : ℝ) :
    gradientAction w e (fun q j x => σ * g q j x) s = σ * gradientAction w e g s := by
  unfold gradientAction
  simp only [Finset.mul_sum, ← integral_const_mul, mul_left_comm σ]

theorem moving_sub (N : ℕ) (a b : ℝ × Cell d → ℝ) :
    movingSum N (fun z => a z - b z) = fun z => movingSum N a z - movingSum N b z := by
  funext z
  simp only [movingSum, sum_sub_distrib]

theorem moving_integrable {μ : Measure (ℝ × (Fin N → Cell d))}
    (ha : ∀ i, Integrable (a ∘ timePosition i) μ) : Integrable (movingSum N a) μ :=
  integrable_finset_sum _ fun i _ => ha i

theorem WeakHeat.integral (h : WeakHeat σ g a b C t) (hs : s ∈ Icc 0 t)
    (hg : GradientSlab ρ w e s)
    (ha : ∀ i, Integrable (a ∘ timePosition i) (particleLaw (jointVolume N d) ρ s))
    (hb : ∀ i, Integrable (b ∘ timePosition i) (particleLaw (jointVolume N d) ρ s)) :
    (∫ z, movingSum N b z ∂particleLaw (jointVolume N d) ρ s) =
      (∫ z, movingSum N a z ∂particleLaw (jointVolume N d) ρ s) +
      σ * gradientAction w e g s := by
  have hu := h.path.integral hs hg (fun i => (ha i).sub (hb i))
  rw [moving_sub, integral_sub (moving_integrable ha) (moving_integrable hb),
    gradientAction_mul] at hu
  linarith

theorem Test.heat_integral {ψ : ℝ × Cell d → ℝ} (h : Test ψ)
    (hr : RegularGradient (testGradient ψ) C t) (σ : ℝ) (hs : s ∈ Icc 0 t)
    (hg : GradientSlab ρ w e s)
    (ha : Integrable (movingSum N (timeDerivative ψ)) (particleLaw (jointVolume N d) ρ s)) :
    (∫ z, movingSum N (heatOperator σ ψ) z ∂particleLaw (jointVolume N d) ρ s) =
      (∫ z, movingSum N (timeDerivative ψ) z ∂particleLaw (jointVolume N d) ρ s) +
      σ * gradientAction w e (testGradient ψ) s := by
  letI := hg.probability.spacetime_finite le_rfl
  have hi := h.lap_integrable (prefix_time ρ hs.2)
  unfold heatOperator
  rw [moving_sub]
  have he : movingSum N (fun z => σ * testLap ψ z) = fun z => σ * movingSum N (testLap ψ) z :=
    funext fun _ => (Finset.mul_sum ..).symm
  rw [he, integral_sub ha ((moving_integrable hi).const_mul σ), integral_const_mul,
    (h.path hr).integral hs hg hi, mul_neg, sub_neg_eq_add]

theorem WeakHeat.integralLimit (h : WeakHeat σ g a b C t)
    (hφ : ∀ n, Test (φ n)) (hl : GradientLimit (fun n => testGradient (φ n)) g C t)
    (hp : ProbabilityData ρ t) (hs : s ∈ Icc 0 t) (hg : σ ≠ 0 → GradientSlab ρ w e s)
    (ha : ∀ i, IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => timeDerivative (φ n) ∘ timePosition i) (a ∘ timePosition i))
    (hb : ∀ i, Integrable (b ∘ timePosition i) (particleLaw (jointVolume N d) ρ s)) :
    IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => movingSum N (heatOperator σ (φ n))) (movingSum N b) := by
  letI := hp.spacetime_finite hs.2
  have hu := IntegralLimit.moving (U := fun n => timeDerivative (φ n)) ha
  refine ⟨?_, moving_integrable hb, ?_⟩
  · intro n
    unfold heatOperator
    rw [moving_sub]
    exact (hu.seq n).sub (moving_integrable fun i =>
      ((hφ n).lap_integrable (prefix_time ρ hs.2) i).const_mul σ)
  by_cases hz : σ = 0
  · have he : movingSum N a =ᵐ[particleLaw (jointVolume N d) ρ s] movingSum N b := by
      filter_upwards [particleLaw_ae_cell ρ hs (h.zero hz)] with z hq
      exact sum_congr rfl fun i _ => hq i
    have heq (n) : heatOperator σ (φ n) = timeDerivative (φ n) := by
      funext z
      simp [heatOperator, hz]
    simpa only [heq, integral_congr_ae he] using hu.tendsto
  · rw [h.integral hs (hg hz) (fun i => (ha i).limit) hb]
    refine (hu.tendsto.add ((hl.action hs.2 (hg hz)).const_mul σ)).congr'
      (Eventually.of_forall fun n => ?_)
    exact ((hφ n).heat_integral (hl.seq n) σ hs (hg hz) (hu.seq n)).symm

end JabinWang.Inviscid
