import JabinWang.MomentReference
import JabinWang.Theorem2Closed

/-!
# Theorem 2 and Remark 7 under weighted moment hypotheses on the torus
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L G M σ τ T : ℝ}
  {e : Fin d → E}

namespace Inviscid

noncomputable def momentComparisonConstant (d : ℕ) (G M V σ T : ℝ) :=
  comparisonConstant d (densityFloor d G) (densityCeiling d G)
    (momentDerivative d G M) M V σ T

end Inviscid

/-- Theorem 2 for all particle viscosities, including zero. Neither
a uniform derivative bound nor a lower or upper bound on the density
is an input. All reference constants come from the moment rates. -/
theorem theorem2_moments (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : MomentReference r T G M) (heq : FunctionFluxEquation K F r e σ T) :
    ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ T →
        LinearEstimate ρ r (momentComparisonConstant d G M (divergenceSize f) σ T)
          (A + L) σ τ T :=
  theorem2_hessian e hd hT hσ (densityFloor_pos d G) hr.hessian_nonneg hF hk
    hr.first_order heq hr.hessian

/-- One reference version works for all particle numbers, all
viscosities and both classes of velocities. The same traces support
the quadratic estimate when the particle diffusivity is positive. -/
theorem theorem2_moments_closed (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : MomentReference r T G M) (heq : FunctionFluxEquation K F r e σ T) :
    ∃ v, ClosedFamily r v e F f K D A L (densityFloor d G)
      (momentComparisonConstant d G M (divergenceSize f) σ T)
      (weightedCoefficient d (densityCeiling d G) G M)
      (d * (d * momentDerivative d G M / densityFloor d G)) σ T :=
  theorem2_weighted_closed e hd hT hσ hr.score_nonneg hr.hessian_nonneg hF hk
    hr.nonnegative heq hr.score hr.hessian

/-- The torus version of Remark 7 with the weak logarithmic derivatives
used in the statement of Theorem 2. The old density and derivative
bounds do not occur in the estimate, also for unequal diffusivities. -/
theorem remark7_torus (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (hT : 0 < T) (hσ : 0 ≤ σ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r T 0 B C) (heq : FunctionFluxEquation K F r e σ T)
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogGradientSlice (r t) G)
    (hh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M) :
    ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ T →
        LinearEstimate ρ r (momentComparisonConstant d G M (divergenceSize f) σ T)
          (A + L) σ τ T :=
  theorem2_moments e hd hT hσ hF hk (hr.log_moments e hd hT hG hM hF hk heq hg hh) heq
end JabinWang
