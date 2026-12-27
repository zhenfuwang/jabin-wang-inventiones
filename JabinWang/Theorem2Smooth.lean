import JabinWang.InviscidBounds
import JabinWang.InviscidTransfer
import JabinWang.InviscidHorizon

/-!
# Section 2.7 for smooth positive reference solutions

The constant in the shifted estimate uses only the moment bound.
The uniform finite-horizon statement chooses the constants before
the particle number, particle diffusivity and particle solution.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {σ τ t c A L B G : ℝ}

/-- Quadratic mismatch for positive particle diffusivity, also valid
when both diffusivities vanish. Equal diffusivities need no uniform
bound on the score in the comparison constant. -/
theorem theorem2_smooth (hN : 0 < N) (ht : 0 < t) (hτ : 0 ≤ τ)
    (hσ : τ = 0 → σ = 0) (hc : 0 < c) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hB : 0 ≤ B) (hb : ∀ u, |D u| ≤ L) (hz : D 0 = 0)
    (hr : SmoothReference r t c) (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t)
    (hm : MomentBounds K r A B t) (hG : σ ≠ τ → ScoreBound e (fun q => logScore (r q)) G t)
    (hp : EmpiricalSolution ρ w e F f K D τ t) :
    Estimate ρ r (coefficient d B) (A + L) σ τ G t := by
  obtain ⟨_, hlog⟩ := smooth_path hr hc
  exact estimate_of_log_test hN ht hτ hσ hp.toEnergyPath hlog hF hk
    (smooth_moment_path hr hc hA hL hB hb hm) hz (fun h => safeLog_score hr hc (hG h))
    (fun h0 => hp.smooth_log ht.le hτ hσ h0 he hF hk hb hz hr hc heq)

/-- Equal viscosity, including the transport equation. -/
theorem theorem2_equal (hN : 0 < N) (ht : 0 < t) (hσ : 0 ≤ σ)
    (hc : 0 < c) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hA : 0 ≤ A) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hb : ∀ u, |D u| ≤ L) (hz : D 0 = 0) (hr : SmoothReference r t c)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t)
    (hm : MomentBounds K r A B t) (hp : EmpiricalSolution ρ w e F f K D σ t) :
    LinearEstimate ρ r (coefficient d B) (A + L) σ σ t :=
  (theorem2_smooth (G := 0) hN ht hσ id hc he hF hk hA hL hB hb hz hr heq hm
    (fun h => (h rfl).elim) hp).equal

/-- One finite-horizon constant for all particle systems. Both the
bounded and the odd inverse-distance kernels are covered. -/
theorem theorem2_smooth_uniform (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hv : VelocityBound K A) (hb : ∀ u, |D u| ≤ L)
    (hz : D 0 = 0) (hr : SmoothReference r t c)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, EmpiricalSolution ρ w e F f K D τ t →
        LinearEstimate ρ r M (A + L) σ τ t := by
  obtain ⟨C, hlog⟩ := smooth_path hr hc
  obtain ⟨B, hB, hm, hG⟩ := smooth_bounds hr hc he hv
  have hC := (abs_nonneg _).trans (hlog.bound 0 (left_mem_Icc.mpr ht.le) 0)
  have hV : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  have hM := (coefficient_pos d hB).le
  refine ⟨horizonConstant (coefficient d B) B C (divergenceSize f) σ t,
    by unfold horizonConstant; positivity, fun N hN τ hτ ρ w hp => ?_⟩
  exact hp.toEnergyPath.linear hN ht.le hσ hτ hA hL hM hlog hF hk.divergence.measurable hb hz
    fun hle => theorem2_smooth hN ht hτ (by intro h; linarith) hc he hF hk hA hL hB hb hz hr heq
      hm (fun _ => hG) hp

end JabinWang
