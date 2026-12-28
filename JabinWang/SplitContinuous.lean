import JabinWang.Theorem1SplitKL

/-!
# The split estimate on prescribed continuous traces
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

/-- No time exceptions remain when the given laws have continuous traces. -/
theorem theorem1_split_continuous (hN : 0 < N) (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) (ha : curvatureRate r T ≠ ⊤)
    (hv : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) (hs : s ∈ Icc 0 T) :
    particleKL (torusVolume d) (ρ s) (r s) + 1 / N ≤ splitUpper ρ r κ f T σ τ β c s := by
  exact (theorem1_split_shifted hN hT (hβ.trans_le hle) e hk hd hF hc
    (hr.data (referenceExponent_mem d)).1 heq hsol ha).continuous hβ hle hv hρ hs
end JabinWang
