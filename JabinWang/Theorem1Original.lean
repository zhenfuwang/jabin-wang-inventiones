import JabinWang.Theorem1SplitW1KL

/-!
# Theorem 1 in the two infimum norms under the stated Sobolev hypotheses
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

/-- A single finite Sobolev exponent suffices for this statement. No
growth hypothesis on the family of second derivative bounds is used.
The coefficient accepts any positive lower bound for the particle
diffusivity, including the reference diffusivity when it is smaller. -/
theorem theorem1_original_traces (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReferenceData r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ShiftedKL ρ r e F f κ σ τ T c (fun β => w1ComparisonConstant ρ r f T σ τ β c) := by
  obtain ⟨G,hG⟩ := SingularFlow.first_order hr
  exact theorem1_split_w1_closed hN hT hτ e hk hd hF hc hG heq hsol

/-- Theorem 1 on the input densities. The shift 1/N remains on both
sides. Infinite initial relative entropy is allowed. -/
theorem theorem1_original (hN : 0 < N) (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    let M := w1ComparisonConstant ρ r f T σ τ β c
    let K := frobeniusKernelNorm κ
    ∀ᵐ s ∂volume.restrict (Icc 0 T), particleKL (torusVolume d) (ρ s) (r s) + 1/N ≤
      ENNReal.ofReal (Real.exp (M * (K + K ^ 2) * s)) *
        (particleKL (torusVolume d) (ρ 0) (r 0) + 1/N +
          ENNReal.ofReal (M * (1 + s * (1 + K ^ 2)) * |σ-τ|)) :=
  (theorem1_original_traces hN hT (hβ.trans_le hle) e hk hd hF hc
    (hr.data (referenceExponent_mem d)).1 heq hsol).ae hβ hle

theorem theorem1_original_continuous (hN : 0 < N) (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hv : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) (hs : s ∈ Icc 0 T) :
    let M := w1ComparisonConstant ρ r f T σ τ β c
    particleKL (torusVolume d) (ρ s) (r s) + 1/N ≤ shiftedKLUpper ρ r κ σ τ M s :=
  (theorem1_original_traces hN hT (hβ.trans_le hle) e hk hd hF hc
    (hr.data (referenceExponent_mem d)).1 heq hsol).continuous hβ hle hv hρ hs
end JabinWang
