import JabinWang.Theorem1W1ProductLaw
import JabinWang.Theorem1W1Family
import JabinWang.ReferenceParticles

/-!
# Independent initial data for a first-order reference
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}
  {B C θ H S : ℝ} {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

open Inviscid

/-- One sequence of entropy solutions with independent initial particles.
Proposition 1 and all the comparison bounds use the same representatives. -/
structure W1ProductFamily (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
    (w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E)
    (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (T σ c B C : ℝ) (ν : ℕ → ℝ) : Prop
    extends SelectedFamily ρ ρ r v e F f κ T σ c ν (fun p => W1Reference p T c B (d*C)) where
  particle : ∀ N, 0 < N →
    Proposition1Solution (productDensity N (r 0)) (ρ N) (w N) e F f κ (ν N) (ν N) T
  initialKL : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) = 0

theorem theorem1_w1_product (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hb : MemLp F ∞ (torusVolume d)) (hν : ∀ N, 0 < N → 0 < ν N) :
    ∃ v ρ w, W1ProductFamily ρ w r v e F f κ T σ c B C ν := by
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  have h := hv.toReferenceVersion
  have hex (N : ℕ) (hN : 0 < N) :
      ∃ ρ w, Proposition1Solution (productDensity N (r 0)) ρ w e F f κ (ν N) (ν N) T := by
    obtain ⟨hn, hm, hi⟩ := h.initial_product hT.le N
    have hf := (h.finite_iff hT.le hN hn hm).mp (hi.trans_ne ENNReal.zero_ne_top)
    exact proposition1 hN hT (hν N hN) le_rfl e hk hd hF hb hn hm hf
  choose! ρ w hw using hex
  have hz (N) (hn : 0 < N) : particleKL (torusVolume d) (ρ N 0) (r 0) = 0 :=
    (particleKL_congr (hw N hn).initial_law (ae_eq_refl _)).trans (h.initial_product hT.le N).2.2
  refine ⟨v, ρ, w, ⟨h, hT, hσ, hv.regularity, hv.equation, ?_⟩, hw, hz⟩
  intro N hn
  exact (hw N hn).w1_law hn (hν N hn) hT hσ hc e hk hd hF hr heq h
    ((hz N hn).trans_ne ENNReal.zero_ne_top)

end JabinWang
