import JabinWang.Theorem1W1Fisher
import JabinWang.ComparisonEvolution

/-!
# Exact entropy production and Fisher control at first-order regularity
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p : ℝ × Cell d → ℝ} {B' C : ℝ}

open FirstOrder
open RoughReference

variable {T : ℝ}

/-- The test against the logarithm gives an equality once the slack in
(8) is included. The relative score uses the weak derivatives of the
original reference density. The estimates use the same representatives,
including at the final time. -/
theorem theorem1_w1_balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    ∃ q w p, EndpointSolution ρ q w e F f κ τ T ∧ StrongTraceAt ρ q T 0 (ρ 0) ∧
      SelectedDensity r p T c B (d*C) ∧ SpaceTimeFluxEquation κ F (Function.curry p) e σ T ∧
      ReferenceVersion r (Function.curry p) T c ∧
      ∀ v, ReferenceVersion r v T c →
        Conclusions ρ q w e r v κ f T σ τ c ∧
        IntegralBalance (curve q (entropyCeiling q w f κ τ) v)
          (relativeRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p σ τ) T ∧
        ScoreEvolution (jointVolume N d) q (densityScore q w) (canonicalScore N e r)
          (interactionRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p)
          (fun s => particleEntropy (torusVolume d) (q s) (v s))
          (entropyDefect q w f κ τ) σ τ T := by
  obtain ⟨q, w, hq, hs, hall⟩ := theorem1_w1_fisher hN hT hτ e hk hd hF h0 hsol
  obtain ⟨⟨p, hp, he⟩, hu⟩ := hall hc hr heq
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  exact ⟨q, w, p, hq, hs, hp, he, hp.reference hc, fun v hv => ⟨hu v hv,
    balance hN hT hτ e hk hd hF h0 hq hp hC hc he.compact hv,
    evolution hN hT hτ e hk hd hF h0 hq hp hC hc he.compact hr.measurable hv⟩⟩

end JabinWang
