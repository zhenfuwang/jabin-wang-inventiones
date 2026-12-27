import JabinWang.InviscidLogLower
import JabinWang.Theorem2Hessian

/-!
# Theorem 2 on a fixed time interval

The reference is given by its weak equation and the finite spatial
norms occurring in the theorem. Its first derivative bound C never
enters the estimate. The comparison holds for both classes of kernels
and includes zero viscosity on either side. The dependence on the
length of the interval in the linear error is necessary in general.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {B C A L J M σ t : ℝ}

noncomputable def theorem2Constant (d : ℕ) (B J M V σ t : ℝ) :=
  comparisonConstant d (Real.exp (-J)) B (B * J) M V σ t

theorem theorem2Constant_pos {V : ℝ} (d : ℕ) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (B : ℝ) :
    0 < theorem2Constant d B J M V σ t := by
  have hc := coefficient_pos d (slopeConstant_nonneg d (Real.exp (-J)) B hM)
  have hlog : 0 ≤ max (-Real.log (Real.exp (-J))) (Real.log B) := by
    rw [Real.log_exp, neg_neg]
    exact hJ.trans (le_max_left _ _)
  unfold theorem2Constant comparisonConstant
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  unfold firstOrderConstant horizonConstant
  positivity

theorem Inviscid.W1Reference.of_log (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hJ : 0 ≤ J)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hlog : ∀ᵐ q ∂volume.restrict (Icc 0 t), W1Slice (fun x => Real.log (r q x)) J J) :
    W1Reference r t (Real.exp (-J)) B (B * J) := by
  obtain ⟨K',D',hn⟩ := hk.normalize hd
  obtain ⟨p,hp⟩ := hr.select ht e.orthonormal hF hn.kernel (functionFlux_congr heq hn.agree)
  exact hr.log_bound hp hJ hlog

/-- The finite-horizon form of (16), with an explicit constant independent of N and τ. -/
theorem theorem2 (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hlog : ∀ᵐ q ∂volume.restrict (Icc 0 t), W1Slice (fun x => Real.log (r q x)) J J)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r (theorem2Constant d B J M (divergenceSize f) σ t)
          (A + L) σ τ t :=
  theorem2_hessian e hd ht hσ (Real.exp_pos _) hM hF hk
    (hr.of_log e hd ht hJ hF hk heq hlog) heq hs

/-- Bounded velocities need only first order bounds on the density and its logarithm. -/
theorem theorem2_bounded_log (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hJ : 0 ≤ J)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hlog : ∀ᵐ q ∂volume.restrict (Icc 0 t), W1Slice (fun x => Real.log (r q x)) J J) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r
          (firstOrderConstant d (Real.exp (-J)) B (d * (B * J))
            (d * (d * (B * J) / Real.exp (-J))) (divergenceSize f) σ t)
          (A + L) σ τ t :=
  theorem2_bounded e hd ht hσ (Real.exp_pos _) hF hk hv
    (hr.of_log e hd ht hJ hF hk heq hlog) heq

end JabinWang
