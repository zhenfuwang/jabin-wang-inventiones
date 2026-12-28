import JabinWang.SkewMomentSolution
import JabinWang.SkewInitialComparison
import JabinWang.Theorem1FormBound

/-!
# A distributional velocity and an ordinary field at the weak critical exponent
-/

namespace JabinWang

open MeasureTheory Set Existence
open scoped ENNReal

variable {N d : ℕ} {T τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
    {p : Config N d → ℝ}

/-- All observations in the shifted bounds and the two estimates of
Proposition 1 hold on one representative. -/
theorem proposition1_skew_of_form_bound (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.MomentSolution A p q w e F f κ σ τ T := by
  obtain ⟨P,hp⟩ := Initial.of_ae hn hm h₀
  obtain ⟨ρ,w,h⟩ := Skew.exists_compact_of_form_bound A hT.le (hσ.trans_le hle)
    e.orthonormal hk hd hF hb P
  obtain ⟨q,_,hq⟩ := h.select hN hT hσ hle e hk hd hF hb hp
  exact ⟨q,w,hq⟩

/-- Choose the particle solution before the reference density, its
regularity bounds and the comparison diffusivity. -/
theorem theorem1_skew_from_initial_of_form_bound (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.MomentSolution A p q w e F f κ τ τ T ∧
      ∀ {σ c B C : ℝ} {r : ℝ → Cell d → ℝ}, 0 < σ → σ ≤ τ → 0 < c →
        Inviscid.W1Reference r T c B C → Skew.ReferenceEquation A κ F r e σ T →
        ∃ v, Skew.Comparison A q q w r v e F f κ T σ τ c ∧
          RoughReference.Conclusions q q w e r v κ f T σ τ c := by
  obtain ⟨q,w,hq⟩ :=
    proposition1_skew_of_form_bound A hN hT hτ le_rfl e hk hd hF hb hn hm h₀
  refine ⟨q,w,hq,?_⟩
  intro σ c B C r hσ hle hc hr heq
  obtain ⟨v,hv,hi⟩ := hq.toConstructed.compare hN hT hσ hle e hk hd hF hc hr heq
  exact ⟨v,hv,(hv.finite hi).2.2⟩

/-- Weak L^(d/2) applies to the ordinary part alone. The distributional
part is unrestricted within the class of bounded skew potentials. -/
theorem theorem1_skew_from_initial_weak_critical (A : Skew.Potential d)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hdim : 2 < d) {D : ℝ} (hb : WeakTail (torusVolume d) ((d:ℝ)/2) (fun x => ‖F x‖) D)
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Skew.MomentSolution A p q w e F f κ τ τ T ∧
      ∀ {σ c B C : ℝ} {r : ℝ → Cell d → ℝ}, 0 < σ → σ ≤ τ → 0 < c →
        Inviscid.W1Reference r T c B C → Skew.ReferenceEquation A κ F r e σ T →
        ∃ v, Skew.Comparison A q q w r v e F f κ T σ τ c ∧
          RoughReference.Conclusions q q w e r v κ f T σ τ c :=
  theorem1_skew_from_initial_of_form_bound A hN hT hτ e hk hd hF (hb.formMultiplier hdim) hn hm h₀

/-- Without the skew component the same construction recovers the
solution and reference estimates of Theorem 1 for ordinary fields. -/
theorem theorem1_form_bound_from_skew (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Theorem1Solution p q w e F f κ σ τ T ∧
      ShiftedControl p q T (currentCoefficient N κ f τ T) := by
  obtain ⟨q,w,h⟩ := proposition1_skew_of_form_bound 0 hN hT hσ hle e hk hd hF hb hn hm h₀
  exact ⟨q,w,h.toProposition1Solution.original.theorem1 hN hT hσ hle e hk hd hF h.current,h.shifted⟩

end JabinWang
