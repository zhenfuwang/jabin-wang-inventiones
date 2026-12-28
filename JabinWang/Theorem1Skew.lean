import JabinWang.SkewResult
import JabinWang.SingularSobolev
import JabinWang.Theorem1Compact
import JabinWang.SkewReferenceZero

/-!
# Theorem 1 with a distributional divergence-free external velocity
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

variable {A : Skew.Potential d} {C T : ℝ} {S : Set ℝ}

/-- Both velocities may contain the row divergence of the same bounded
skew matrix. The reference only needs first weak spatial derivatives. -/
theorem theorem1_skew_w1 (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : Inviscid.W1Reference r T c B C) (heq : Skew.ReferenceEquation A κ F r e σ T)
    (hsol : Skew.EntropySolution A ρ e F f κ τ T) :
    ∃ v q w, Skew.Comparison A ρ q w r v e F f κ T σ τ c := by
  obtain ⟨v,hv⟩ := Skew.uniform hT hc e hk hd hF hr heq
  obtain ⟨w,hw⟩ := hsol
  obtain ⟨q,hq⟩ := hv.compare hN hT hσ hle hc hr hw
  exact ⟨v,q,w,hq⟩

theorem theorem1_skew_of_exponent (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r T c S) (hp : referenceExponent d ∈ S)
    (heq : Skew.ReferenceEquation A κ F r e σ T)
    (hsol : Skew.EntropySolution A ρ e F f κ τ T) :
    ∃ v q w, TorusReference v T c S ∧ Skew.Comparison A ρ q w r v e F f κ T σ τ c := by
  obtain ⟨_,hr'⟩ := SingularFlow.of_exponent hr hp
  obtain ⟨v,q,w,h⟩ := theorem1_skew_w1 hN hT hσ hle hc e hk hd hF hr' heq hsol
  exact ⟨v,q,w,h.reference.torus hT.le hr,h⟩

/-- The finite-exponent hypotheses of the paper with the additional
skew velocity. The upper bound has the original coefficient. -/
theorem theorem1_skew (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r T c) (heq : Skew.ReferenceEquation A κ F r e σ T)
    (hsol : Skew.EntropySolution A ρ e F f κ τ T) :
    ∃ v q w, TorusReference v T c ∧ Skew.Comparison A ρ q w r v e F f κ T σ τ c :=
  theorem1_skew_of_exponent hN hT hσ hle hc e hk hd hF hr (referenceExponent_mem d) heq hsol

/-- Recover the exact statement of Theorem 1 by setting the skew potential
to zero. The comparison proof goes through first-order approximation. -/
theorem theorem1_from_skew (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r T c S) (hp : referenceExponent d ∈ S)
    (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    Theorem1 ρ r e F f κ T σ τ c S := by
  obtain ⟨_,hr'⟩ := SingularFlow.of_exponent hr hp
  obtain ⟨v,q,w,hv,h⟩ := theorem1_skew_of_exponent hN hT hσ hle hc e hk hd hF hr hp
    ((Skew.zero_reference_iff hr' hT.le).mpr heq) (Skew.zero_entropy_iff.mpr hsol)
  obtain ⟨_,_,hu,hs⟩ := h.regularity
  have hf := SingularFlow.space_time hs hu.gradient_nonneg hT e.orthonormal hF hk
    ((Skew.zero_reference_iff hu hT.le).mp h.equation)
  exact ⟨v,q,h.reference,hv,hf,h.version,⟨w,Skew.zero_solution_iff.mp h.solution.toSolution⟩,
    h.solution.nonneg,h.solution.mass,h.invariant,h.upper,fun hi =>
      ((h.finite hi).2.2.initial hσ).paper hle⟩

end JabinWang
