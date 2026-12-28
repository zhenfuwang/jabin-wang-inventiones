import JabinWang.ShiftedKL
import JabinWang.SingularFlux

/-!
# The finite and infinite initial entropy cases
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

/-- Only the finite case needs the entropy comparison. Selection of
the reference in the infinite case uses just the first-order equation. -/
theorem shiftedKL_of_comparison (hN : 0 < N) (hT : 0 < T)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) (m : ℝ → ℝ)
    (hfin : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ →
      ∃ q w v, ComparisonTraces ρ q w e r v F f κ σ τ T c ∧ ∀ β, 0 < β → β ≤ τ →
        ∃ J, SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c) J ∧
          EntropyMajorant ρ r κ f T σ τ β c J (m β)) :
    ShiftedKL ρ r e F f κ σ τ T c m := by
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · obtain ⟨q,w,v,h,hb⟩ := hfin h0
    have hq := h.particles.solution
    refine ⟨v,q,h.reference,h.particles.version,⟨w,hq.toCompactEntropySolution⟩,
      hq.nonneg,hq.mass,?_,fun hv hρ _ hs =>
        Or.inl (h.particles.kl_eq hT h.reference hv hρ hs)⟩
    intro β hβ hl s hs
    obtain ⟨J,hJ,hm⟩ := hb β hβ hl
    exact h.kl hJ hm hN hβ hs
  obtain ⟨p,hp,_⟩ := SingularFlow.select hr hT e.orthonormal hF hk heq
  have hv := hp.reference hc
  obtain ⟨w,hw⟩ := hsol
  obtain ⟨q,hq,hp',hm⟩ := hw.toProbabilityData.version
  have hinf := not_ne_iff.mp (mt (hv.initial_kl hT.le hN hw.toProbabilityData).1.mp h0)
  refine ⟨_,q,hv,hq,⟨w,hw.congr hq⟩,hp',fun t _ => hm t,?_,fun _ _ _ _ => Or.inr hinf⟩
  intro β _ _ s _
  rw [shiftedKLUpper_infinite hinf]
  exact le_top
end JabinWang
