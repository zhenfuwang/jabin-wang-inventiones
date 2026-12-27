import JabinWang.Theorem1W1Law
import JabinWang.ClosedChaos

/-!
# One family of representatives for a first-order comparison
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

/-- Select one reference and a single curve for each positive particle
count. All the conclusions of the family lemmas concern these same curves. -/
theorem theorem1_w1_family (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < ν N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (ν N) T) :
    ∃ v q, SelectedFamily ρ q r v e F f κ T σ c ν (fun p => W1Reference p T c B (d*C)) := by
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  have hex (N : ℕ) : ∃ p, 0 < N → SelectedLaw (ρ N) p r v e F f κ T σ (ν N) c := by
    by_cases hn : 0 < N
    · obtain ⟨p, hp⟩ := hv.law hn hσ (hτ N hn) (hsol N hn)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨ρ N, fun h => (hn h).elim⟩
  choose q hq using hex
  exact ⟨v, q, hv.toReferenceVersion, hT, hσ, hv.regularity, hv.equation, hq⟩

theorem corollary1_w1_closed (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < ν N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (ν N) T)
    (hlim : Tendsto ν atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∃ v q, SelectedFamily ρ q r v e F f κ T σ c ν (fun p => W1Reference p T c B (d*C)) ∧
      Tendsto (fun N => intervalKL (q N) v T) atTop (𝓝 0) ∧
      ((∀ N, 0 < N → ExchangeableOn (ρ N) T) →
        ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (q N) v T) atTop (𝓝 0)) := by
  obtain ⟨v, q, h⟩ := theorem1_w1_family hT hσ hc e hk hd hF hr heq hτ hsol
  exact ⟨v, q, h, h.tendsto hlim h0⟩

end JabinWang
