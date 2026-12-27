import JabinWang.Theorem1W1Fisher

/-!
# A single first-order reference for all particle systems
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

/-- The same continuous comparison density works for every particle count,
particle diffusivity and entropy solution. The initial relative entropy
may be infinite. -/
structure W1Theorem1 (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (T σ c B C : ℝ) : Prop extends ReferenceVersion r v T c where
  selected : SelectedDensity r (Function.uncurry v) T c B (d*C)
  regularity : W1Reference v T c B (d*C)
  equation : SpaceTimeFluxEquation κ F v e σ T
  estimate : ∀ {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {τ : ℝ},
    0 < N → 0 < τ → EntropySolution ρ e F f κ τ T →
    ∃ q w, ParticleVersion ρ q T ∧ CompactEntropySolution ρ w e F f κ τ T ∧
      ClosedEntropySolution q w e F f κ τ T ∧ QuadraticEstimate ρ q r v κ T σ τ c ∧
      (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
        EndpointSolution ρ q w e F f κ τ T ∧ StrongTraceAt ρ q T 0 (ρ 0) ∧
        Conclusions ρ q w e r v κ f T σ τ c)

theorem theorem1_w1_uniform (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    ∃ v, W1Theorem1 r v e F f κ T σ c B C := by
  obtain ⟨p, hp, he⟩ := SingularFlow.full_reference hr hT e.orthonormal hF hk heq
  have hv := hp.reference hc
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  refine ⟨Function.curry p, hv, hp, SingularFlow.selected_reference hp hC, he, ?_⟩
  intro N ρ τ hN hτ hsol
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · obtain ⟨q, w, hq, hs, hall⟩ := theorem1_w1_fisher hN hT hτ e hk hd hF h0 hsol
    have h := (hall hc hr heq).2 _ hv
    exact ⟨q, w, hq.version, hq.solution.toCompactEntropySolution.congr hq.version.symm,
      hq.solution, h.quadratic, fun _ => ⟨hq, hs, h⟩⟩
  obtain ⟨w, hw⟩ := hsol
  obtain ⟨q, hq, hn, hm⟩ := hw.toProbabilityData.version
  have hinf := mt (hv.initial_kl hT.le hN hw.toProbabilityData).1.mp h0
  exact ⟨q, w, hq, hw, hw.closed hT hτ e hk hd hF hq hn (fun s _ => hm s)
      (fun hi => (h0 hi).elim),
    quadraticEstimate_of_traces hN hT.le hv hw.toProbabilityData (fun hi => (hinf hi).elim),
    fun hi => (hinf hi).elim⟩

end JabinWang
