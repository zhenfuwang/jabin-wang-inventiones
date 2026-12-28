import JabinWang.SkewInitialComparison

/-!
# Theorem 1 from prescribed initial data with a common skew velocity
-/

namespace JabinWang

open MeasureTheory Set Existence
open scoped ENNReal

variable {N d : ℕ} {T τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
    {p : Config N d → ℝ}

/-- The law and its weak gradient are fixed before the comparison
diffusivity or the reference solution is specified. -/
theorem theorem1_skew_from_initial_of_multiplier (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FieldMultiplier F e)
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.Constructed A p q w e F f κ τ T ∧
      ∀ {σ c B C : ℝ} {r : ℝ → Cell d → ℝ}, 0 < σ → σ ≤ τ → 0 < c →
        Inviscid.W1Reference r T c B C → Skew.ReferenceEquation A κ F r e σ T →
        ∃ v, Skew.Comparison A q q w r v e F f κ T σ τ c ∧
          RoughReference.Conclusions q q w e r v κ f T σ τ c := by
  obtain ⟨q,w,hq⟩ := Skew.exists_constructed A hN hT hτ e hk hd hF hb hn hm h₀
  refine ⟨q,w,hq,?_⟩
  intro σ c B C r hσ hle hc hr heq
  obtain ⟨v,hv,hi⟩ := hq.compare hN hT hσ hle e hk hd hF hc hr heq
  exact ⟨v,hv,(hv.finite hi).2.2⟩

/-- In particular the ordinary velocity may be any bounded field with
bounded divergence. The additional velocity need not have a density. -/
theorem theorem1_skew_from_initial (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.Constructed A p q w e F f κ τ T ∧
      ∀ {σ c : ℝ} {r : ℝ → Cell d → ℝ}, 0 < σ → σ ≤ τ → 0 < c →
        TorusReference r T c → Skew.ReferenceEquation A κ F r e σ T →
        ∃ v, TorusReference v T c ∧ Skew.Comparison A q q w r v e F f κ T σ τ c ∧
          RoughReference.Conclusions q q w e r v κ f T σ τ c := by
  obtain ⟨q,w,hq⟩ := Skew.exists_constructed A hN hT hτ e hk hd hF
    (FieldMultiplier.of_top e hb) hn hm h₀
  refine ⟨q,w,hq,?_⟩
  intro σ c r hσ hle hc hr heq
  obtain ⟨v,ht,hv,hi⟩ := hq.compare_sobolev hN hT hσ hle e hk hd hF hc hr
    (referenceExponent_mem d) heq
  exact ⟨v,ht,hv,(hv.finite hi).2.2⟩

end JabinWang
