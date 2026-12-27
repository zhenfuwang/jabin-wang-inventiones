import JabinWang.Theorem1Initial
import JabinWang.FisherEstimate

/-!
# Theorem 1 with a relative Fisher estimate

Choose the weak gradient and the representative only once. The
initial-time and closed-interval results hold simultaneously for
all the references, together with the dissipation estimate.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ}

theorem theorem1_fisher (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ q w, EndpointSolution ρ q w e F f κ σN t ∧ StrongTraceAt ρ q t 0 (ρ 0) ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c →
          InitialComparison ρ q r v κ f t σ σN c ∧ FisherEstimate ρ q w e r v κ f t σ σN c := by
  obtain ⟨q, w, hq, hinit, hall⟩ := theorem1_initial hN ht hσN e hk hd hF h0 hsol
  refine ⟨q, w, hq, hinit, ?_⟩
  intro r P σ c hσ hc hr hp heq
  obtain ⟨hv, he⟩ := hall hσ hc hr hp heq
  exact ⟨hv, fun v hz => ⟨he v hz, hq.fisher_estimate hN ht hσN hc e hk hd hF h0 hr hp heq hz⟩⟩

end JabinWang
