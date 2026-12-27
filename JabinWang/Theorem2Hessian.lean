import JabinWang.InviscidHessian
import JabinWang.Theorem2Odd

/-!
# The two velocity classes of Theorem 2

Only the singular branch needs the moment bound on the weak Hessian
of the logarithm. The spatial score and its slope bound are derived
from the data on individual time slices.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ} {c B C A L M U R σ τ t : ℝ}

theorem Inviscid.LinearEstimate.mono (h : LinearEstimate ρ r M R σ τ t)
    (hR : 0 ≤ R) (hu : M ≤ U) : LinearEstimate ρ r U R σ τ t := by
  unfold LinearEstimate at h ⊢
  dsimp only at h ⊢
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hs hst
  have h0 := hst.1
  refine hs.trans (mul_le_mul' ?_ (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _))
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by gcongr))
  · gcongr

theorem theorem2_odd_hessian (e : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (ho : EssentialOdd K A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r
          (firstOrderConstant d c B (d * C) (slopeConstant d c B M) (divergenceSize f) σ t)
          (A + L) σ τ t := by
  refine theorem2_odd_selected e ht hσ hc (slopeConstant_nonneg d c B hM) hF hk ho hr heq ?_
  intro p hp
  have hv := hp.regular (mul_nonneg (Nat.cast_nonneg _) hr.gradient_nonneg)
  filter_upwards [hs,hp.agree,hr.spatial] with q hq ha hw
  exact hq.scored hM (hv.slices q) hc (fun x => (Real.le_norm_self _).trans
    (hp.bounded (q,x))) ha hw.periodic

noncomputable def comparisonConstant (d : ℕ) (c B C M V σ t : ℝ) :=
  max (firstOrderConstant d c B (d * C) (d * (d * C / c)) V σ t)
    (firstOrderConstant d c B (d * C) (slopeConstant d c B M) V σ t)

theorem theorem2_hessian (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r (comparisonConstant d c B C M (divergenceSize f) σ t)
          (A + L) σ τ t := by
  intro N hN τ hτ ρ w hw
  have hR := add_nonneg hk.nonneg hk.div_nonneg
  rcases hk.velocity with hb | ho
  · exact (theorem2_bounded e hd ht hσ hc hF hk hb hr heq N hN τ hτ ρ w hw).mono
      hR (le_max_left _ _)
  exact (theorem2_odd_hessian e ht hσ hc hM hF hk ho hr heq hs N hN τ hτ ρ w hw).mono
    hR (le_max_right _ _)

end JabinWang
