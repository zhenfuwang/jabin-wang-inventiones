import JabinWang.Theorem1SplitW1
import JabinWang.ComparisonKL

/-!
# The shifted KL bound and the equal-viscosity constant
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

/-- All diffusion floors share the same versions, even if the initial
relative entropy is infinite. -/
theorem theorem1_split_w1_closed (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ShiftedKL ρ r e F f κ σ τ T c (fun β => w1ComparisonConstant ρ r f T σ τ β c) := by
  apply shiftedKL_of_comparison hN hT e hk hF hc hr heq hsol
  intro h0
  obtain ⟨q,w,v,h,hb⟩ := equation41_w1 hN hT hτ e hk hd hF h0 hsol hc hr heq
  exact ⟨q,w,v,h,fun β hβ hle => ⟨_,hb β hβ hle,w1_comparison_majorant ρ r f T σ τ c hk hd hβ⟩⟩

theorem theorem1_split_w1_kl (hN : 0 < N) (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    let M := w1ComparisonConstant ρ r f T σ τ β c
    let K := frobeniusKernelNorm κ
    ∀ᵐ s ∂volume.restrict (Icc 0 T), particleKL (torusVolume d) (ρ s) (r s) + 1/N ≤
      ENNReal.ofReal (Real.exp (M * (K + K ^ 2) * s)) *
        (particleKL (torusVolume d) (ρ 0) (r 0) + 1/N +
          ENNReal.ofReal (M * (1 + s * (1 + K ^ 2)) * |σ-τ|)) :=
  (theorem1_split_w1_closed hN hT (hβ.trans_le hle) e hk hd hF hc hr heq hsol).ae hβ hle

/-- Remark 2 with the same finite-particle shift on both sides. -/
theorem theorem1_split_matched (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ σ T) :
    let M := w1MatchedConstant r T σ c
    let K := frobeniusKernelNorm κ
    ∀ᵐ s ∂volume.restrict (Icc 0 T), particleKL (torusVolume d) (ρ s) (r s) + 1/N ≤
      ENNReal.ofReal (Real.exp (M * (K + K ^ 2) * s)) *
        (particleKL (torusVolume d) (ρ 0) (r 0) + 1/N) := by
  simpa [w1ComparisonConstant] using
    theorem1_split_w1_kl hN hT hσ le_rfl e hk hd hF hc hr heq hsol
end JabinWang
