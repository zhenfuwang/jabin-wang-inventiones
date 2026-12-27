import JabinWang.InviscidClosedFamily
import JabinWang.Theorem2HessianQuadratic
import JabinWang.Remark6Log

/-!
# Theorem 2 on the closed interval

Choose a continuous reference independently of the particle system.
For finite initial entropy the selected particle density satisfies
(8), (15) and (16) at every time. The same choice realizes the
quadratic bound whenever the viscosity mismatch permits it, and
hence the time-independent coefficient in the equal viscosity case.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L J G M σ t : ℝ}

theorem theorem2_closed (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hlog : ∀ᵐ q ∂volume.restrict (Icc 0 t), W1Slice (fun x => Real.log (r q x)) J J)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∃ v, ClosedFamily r v e F f K D A L (Real.exp (-J))
      (theorem2Constant d B J M (divergenceSize f) σ t)
      (hessianCoefficient d (Real.exp (-J)) B (B * J) M)
      (d * (d * (B * J) / Real.exp (-J))) σ t := by
  have hu := hr.of_log e hd ht hJ hF hk heq hlog
  have hc := Real.exp_pos (-J)
  exact hu.closed_family hd ht hc e.orthonormal hF hk heq
    (theorem2 e hd ht hσ hJ hM hF hk hr heq hlog hs)
    (theorem2_hessian_quadratic e hd ht hc hM hF hk hu heq hs)

theorem theorem2_bounded_closed (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t) :
    ∃ v, ClosedFamily r v e F f K D A L c
      (firstOrderConstant d c B (d * C) (d * (d * C / c)) (divergenceSize f) σ t)
      (coefficient d (d * (d * C / c))) (d * (d * C / c)) σ t :=
  hr.closed_family hd ht hc e.orthonormal hF hk heq
    (theorem2_bounded e hd ht hσ hc hF hk hv hr heq)
    (theorem2_lipschitz_quadratic e hd ht hc hF hk hv hr heq)

theorem theorem2_weighted_closed (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∃ v, ClosedFamily r v e F f K D A L (densityFloor d G)
      (comparisonConstant d (densityFloor d G) B C M (divergenceSize f) σ t)
      (weightedCoefficient d B G M) (d * (d * C / densityFloor d G)) σ t :=
  (hr.weighted e hd ht hG hF hk heq hg).closed_family hd ht (densityFloor_pos d G)
    e.orthonormal hF hk heq
    (theorem2_weighted e hd ht hσ hG hM hF hk hr heq hg hs)
    (theorem2_quadratic e hd ht hG hM hF hk hr heq hg hs)

theorem theorem2_gradient_closed (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogGradientSlice (r q) G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∃ v, ClosedFamily r v e F f K D A L (densityFloor d G)
      (comparisonConstant d (densityFloor d G) B C M (divergenceSize f) σ t)
      (weightedCoefficient d B G M) (d * (d * C / densityFloor d G)) σ t :=
  theorem2_weighted_closed e hd ht hσ hG hM hF hk hr heq
    (hr.from_log_gradient e hd ht hF hk heq hg) hs

end JabinWang
