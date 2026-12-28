import JabinWang.Proposition1
import JabinWang.AllReferences

/-!
# Theorem 1 directly from initial data
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

/-- The particle law can be fixed before any of the comparison data.
The multiplier condition is used in the existence step. For a given
solution the comparison itself only needs bounded divergence. -/
theorem theorem1_from_initial_of_multiplier (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {ν c : ℝ}, 0 < ν → 0 < c →
        TorusReference r T c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e ν T →
        (∃ v, ReferenceVersion r v T c ∧ TorusReference v T c P ∧ SpaceTimeFluxEquation κ F v e ν T) ∧
        ∀ v, ReferenceVersion r v T c → ReferenceEstimates ρ ρ r v κ f T ν σN c := by
  obtain ⟨ρ,w,h⟩ := proposition1_of_multiplier hN hT hσ hle e hk hd hF hb hn hm h₀
  obtain ⟨_,ht⟩ := h.traces
  refine ⟨ρ,w,h,?_⟩
  intro r P ν c hν hc hr hp heq
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform hT hc e hk hd hF hr hp heq
  exact ⟨⟨v,hv.toReferenceVersion,hv.regularity,hv.equation⟩,
    fun _ => ht.reference_estimates hN hT (hσ.trans_le hle) hν hc e hk hd hF
      ⟨w,h.toCompactEntropySolution⟩ hr hp heq⟩

theorem theorem1_from_initial (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {ν c : ℝ}, 0 < ν → 0 < c →
        TorusReference r T c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e ν T →
        (∃ v, ReferenceVersion r v T c ∧ TorusReference v T c P ∧ SpaceTimeFluxEquation κ F v e ν T) ∧
        ∀ v, ReferenceVersion r v T c → ReferenceEstimates ρ ρ r v κ f T ν σN c :=
  theorem1_from_initial_of_multiplier hN hT hσ hle e hk hd hF
    (FieldMultiplier.of_top e hb) hn hm h₀

end JabinWang
