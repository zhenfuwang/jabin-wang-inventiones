import JabinWang.InviscidEmpirical
import JabinWang.Theorem2Smooth

/-!
# Finite-horizon comparison from compact joint tests

The hypotheses concern a single reference and a fixed kernel. In
particular the resulting constant is independent of all particle
initial data and of the particle diffusivity.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {σ τ t c A L : ℝ}

theorem theorem2_joint (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hv : VelocityBound K A) (hb : ∀ u, |D u| ≤ L)
    (hz : D 0 = 0) (hz' : ∀ j, K j 0 = 0) (hr : SmoothReference r t c)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, JointSolution ρ w e F f K D τ t →
        LinearEstimate ρ r M (A + L) σ τ t := by
  obtain ⟨M, hM, hu⟩ := theorem2_smooth_uniform ht hσ hc he hF hk hA hL hv hb hz hr heq
  exact ⟨M, hM, fun N hN τ hτ ρ w hp => hu N hN τ hτ ρ w (hp.empirical ht.le he hz')⟩

theorem theorem2_functions (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hv : VelocityBound K A) (hb : ∀ u, |D u| ≤ L)
    (hz : D 0 = 0) (hz' : ∀ j, K j 0 = 0) (hr : SmoothReference r t c)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, FunctionEntropySolution ρ w e F f K D τ t →
        LinearEstimate ρ r M (A + L) σ τ t := by
  obtain ⟨M, hM, hu⟩ := theorem2_joint ht hσ hc he hF hk hA hL hv hb hz hz' hr heq
  exact ⟨M, hM, fun N hN τ hτ ρ w hp => hu N hN τ hτ ρ w (JointSolution.of_function he hp)⟩

end JabinWang
