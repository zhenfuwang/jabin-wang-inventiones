import JabinWang.FirstOrderPolynomial
import JabinWang.Theorem1Split

/-!
# Theorem 1 with half the dissipation and no Hessian condition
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

/-- The same signed inequality, before the kernel polynomial is
introduced, holds for every positive diffusion floor. -/
theorem equation41_w1 (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    ∃ q w v, ComparisonTraces ρ q w e r v F f κ σ τ T c ∧ ∀ β, 0 < β → β ≤ τ →
      let L := (gradientMaximum r T).toReal / c
      SplitBalance ρ q w e r v κ f σ τ β T L (firstOrderCost κ β L) := by
  obtain ⟨q,w,v,h⟩ := comparison_traces hN hT hτ e hk hd hF h0 hsol hc hr heq
  have hs := h.particles.sections e hT hτ hk hd hF.measurable h0
  exact ⟨q,w,v,h,fun _ hβ hle => h.absorb hT.le hβ hle
    (hr.interaction_bound hc hT.le heq hk hd hN hβ e.orthonormal hs h.particles.version)⟩

/-- With a positive Lipschitz reference, equation (42) and the
exponential estimate hold simultaneously on common traces. -/
theorem theorem1_split_w1 (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    ∃ q w v, ComparisonTraces ρ q w e r v F f κ σ τ T c ∧
      ∀ β, 0 < β → β ≤ τ →
        let M := w1ComparisonConstant ρ r f T σ τ β c
        let K := frobeniusKernelNorm κ
        let H t := particleEntropy (torusVolume d) (ρ t) (r t)
        let P t := particleEntropy (torusVolume d) (q t) (v t) +
          entropyDefect q w f κ τ t / N + β / 2 * fisherIntegral ρ w e r t
        IntervalIntegrable H volume 0 T ∧ ∀ s ∈ Icc 0 T,
          P s ≤ H 0 + M * (1 + s * (1 + K ^ 2)) * |σ-τ| +
            M * (K + K ^ 2) * ∫ t in (0:ℝ)..s, (H t + 1/N) ∧
          P s + 1/N ≤ Real.exp (M * (K + K ^ 2) * s) *
            (H 0 + 1/N + M * (1 + s * (1 + K ^ 2)) * |σ-τ|) := by
  obtain ⟨q,w,v,h,hb⟩ := equation41_w1 hN hT hτ e hk hd hF h0 hsol hc hr heq
  refine ⟨q,w,v,h,fun β hβ hle => ?_⟩
  have hm := w1_comparison_majorant ρ r f T σ τ c hk hd hβ
  have ha := hb β hβ hle
  obtain ⟨hi,he⟩ := h.equation42 ha hm
  exact ⟨hi,fun s hs => ⟨he s hs,h.growth ha hm hβ hs⟩⟩
end JabinWang
