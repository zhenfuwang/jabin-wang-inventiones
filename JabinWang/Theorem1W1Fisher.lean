import JabinWang.ComparisonClosed
import JabinWang.SingularFull

/-!
# Theorem 1 with a first-order reference and a common particle trace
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

/-- Choose the particle law and its weak derivatives once. The comparisons
then hold simultaneously for every positive, bounded, spatially Lipschitz
weak solution, with either order of diffusivities. No assumption on the
sign of the reference diffusivity is needed for the quadratic estimate. -/
theorem theorem1_w1_fisher (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ∃ q w, EndpointSolution ρ q w e F f κ τ T ∧ StrongTraceAt ρ q T 0 (ρ 0) ∧
      ∀ {r : ℝ → Cell d → ℝ} {σ c B C : ℝ}, 0 < c → W1Reference r T c B C →
        CompactFluxEquation κ F r e σ T →
        (∃ p, SelectedDensity r p T c B (d*C) ∧
          SpaceTimeFluxEquation κ F (Function.curry p) e σ T) ∧
        ∀ v, ReferenceVersion r v T c → Conclusions ρ q w e r v κ f T σ τ c := by
  obtain ⟨q, w, hq, hs, _⟩ := theorem1_initial hN hT hτ e hk hd hF h0 hsol
  refine ⟨q, w, hq, hs, ?_⟩
  intro r σ c B C hc hr heq
  exact ⟨SingularFlow.full_reference hr hT e.orthonormal hF hk heq, fun v hv =>
    conclusions hN hT hτ e hk hd hF h0 hq hc hr heq hv⟩

end JabinWang
