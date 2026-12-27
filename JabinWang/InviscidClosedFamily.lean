import JabinWang.InviscidClosedRates

/-!
# Closed-interval comparisons with a common reference

The reference is fixed before the particle number or viscosity is
chosen. Each particle selection works for all such references.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ σ t A L c B C M U G R : ℝ}
  {r v : ℝ → Cell d → ℝ}

structure ClosedBounds (ρ q : ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (M U G R σ τ t : ℝ) : Prop extends Comparison ρ q r v t where
  linear : ClosedLinear q v M R σ τ t
  quadratic : (τ = 0 → σ = 0) → ClosedQuadratic q v U R σ τ G t

theorem ClosedBounds.equal (h : ClosedBounds ρ q r v M U G R σ σ t) :
    ClosedEqual q v U R t :=
  (h.quadratic id).cancel

structure ClosedFamily (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (A L c M U G σ t : ℝ) : Prop where
  reference : ReferenceVersion r v t c
  equation : FunctionFluxEquation K F v e σ t
  select : ∀ {N : ℕ}, 0 < N → ∀ {τ}, 0 ≤ τ →
    ∀ {ρ : ℝ → (Fin N → Cell d) → ℝ} {w}, WeakSolution ρ w e F f K D A τ t →
    absoluteKL (jointVolume N d) (ρ 0) ≠ ∞ →
    ∃ q, ClosedFlow ρ q w e F f K D A L τ t
  bounds : ∀ {N : ℕ}, 0 < N → ∀ {τ}, 0 ≤ τ →
    ∀ {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w}, ClosedFlow ρ q w e F f K D A L τ t →
    ClosedBounds ρ q r v M U G (A + L) σ τ t

theorem ClosedFamily.apply (h : ClosedFamily r v e F f K D A L c M U G σ t)
    (hN : 0 < N) (hτ : 0 ≤ τ) (hw : WeakSolution ρ w e F f K D A τ t)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∃ q, ClosedFlow ρ q w e F f K D A L τ t ∧ ClosedBounds ρ q r v M U G (A + L) σ τ t := by
  obtain ⟨q, hq⟩ := h.select hN hτ hw h0
  exact ⟨q, hq, h.bounds hN hτ hq⟩

theorem W1Reference.closed_family (hr : W1Reference r t c B C)
    (hd : 0 < d) (ht : 0 < t) (hc : 0 < c) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (heq : FunctionFluxEquation K F r e σ t)
    (hl : ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r M (A + L) σ τ t)
    (hq : ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ → (τ = 0 → σ = 0) →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        Estimate ρ r U (A + L) σ τ G t) :
    ∃ v, ClosedFamily r v e F f K D A L c M U G σ t := by
  obtain ⟨p, hp⟩ := hr.select ht he hF (hk.integrable hd) heq
  refine ⟨Function.curry p, hp.reference hc, hp.equation ht.le heq, ?_, ?_⟩
  · intro N hN τ hτ ρ w hw h0
    exact hw.selection hN hd ht hτ he hF hk h0
  intro N hN τ hτ ρ q w hf
  have hw := hf.solution.toWeakSolution.congr hf.version.symm
  have hcmp := hf.compare hN (hp.reference hc)
  exact ⟨hcmp, hcmp.linear (hl N hN τ hτ ρ w hw),
    fun hz => hcmp.quadratic hN (hq N hN τ hτ hz ρ w hw)⟩

end JabinWang.Inviscid
