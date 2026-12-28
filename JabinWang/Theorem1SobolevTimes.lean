import JabinWang.ReferenceSobolevClosed
import JabinWang.Theorem1Original

/-!
# Theorem 1 with a single reference carrying all spatial bounds up to both endpoints
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {σ : ℝ}

variable {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {f : Cell d → ℝ} {τ : ℝ}

open FirstOrder

/-- All exponents, times and choices of the diffusion floor use the same
two density versions. No pointwise-in-time Sobolev hypothesis is made. -/
theorem theorem1_sobolev_closed (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ∃ v q, ClosedSobolevReference r v T c ∧ SpaceTimeFluxEquation κ F v e σ T ∧
      ParticleVersion ρ q T ∧ EntropySolution q e F f κ τ T ∧ (∀ s x, 0 ≤ q s x) ∧
      (∀ s ∈ Icc 0 T, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
      ∀ β, 0 < β → β ≤ τ → ∀ s ∈ Icc 0 T,
        particleKL (torusVolume d) (q s) (v s) + 1/N ≤
          shiftedKLUpper ρ r κ σ τ (w1ComparisonConstant ρ r f T σ τ β c) s := by
  have hdata := (hr.data (referenceExponent_mem d)).1
  obtain ⟨v, q, hv, hq, hsol', hn, hm, hu, _⟩ :=
    theorem1_original_traces hN hT hτ e hk hd hF hc hdata heq hsol
  have hf := (compactFlux_iff_spaceTime hT hdata hk hd e.orthonormal hF).mp heq
  exact ⟨v, q, hv.sobolev_closed hT hr, hv.spaceTime hT.le hf, hq, hsol', hn, hm, hu⟩

end JabinWang
