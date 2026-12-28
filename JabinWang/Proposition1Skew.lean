import JabinWang.SkewBounds

/-!
# Proposition 1 with a distributional divergence-free velocity
-/

namespace JabinWang

open MeasureTheory Set Existence
open scoped ENNReal

variable {N d : ℕ} {T τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
    {p : Config N d → ℝ}

theorem proposition1_skew_of_multiplier (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FieldMultiplier F e)
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.Proposition1Solution A p q w e F f κ σ τ T := by
  obtain ⟨q,w,hq⟩ := Skew.exists_constructed A hN hT (hσ.trans_le hle) e hk hd hF hb hn hm h₀
  exact ⟨q,w,hq.proposition1 hN hσ hle e hk hd hF⟩

/-- Proposition 1 for any common row divergence of a bounded skew
matrix. Estimates (9) and (10) keep the coefficients of the paper. -/
theorem proposition1_skew (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.Proposition1Solution A p q w e F f κ σ τ T :=
  proposition1_skew_of_multiplier A hN hT hσ hle e hk hd hF (FieldMultiplier.of_top e hb) hn hm h₀

/-- The zero matrix recovers the original existence theorem with the
same estimates, through the separation proof for the augmented current. -/
theorem proposition1_from_skew (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Proposition1Solution p q w e F f κ σ τ T := by
  obtain ⟨q,w,hq⟩ := proposition1_skew 0 hN hT hσ hle e hk hd hF hb hn hm h₀
  exact ⟨q,w,hq.original⟩

end JabinWang
