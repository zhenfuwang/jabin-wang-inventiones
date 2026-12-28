import JabinWang.MomentProblem

/-!
# One family of exact evolutions with uniformly controlled moments
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

namespace System

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) (P : Initial N d) {K : ℝ}

open Balance

/-- All systems have the same entropy production. In addition to the
weak convergence of the populations, the compactness argument supplies
a positive moment coefficient common to the entire family. -/
theorem moment_cluster {ι : Type*} (U : Ultrafilter ι) (hT : 0 ≤ T) (G : ι → System d E)
    (he : ∀ i, (G i).production N T = L.production N T)
    (hK : (L.production N T).Envelope K) :
    ∃ (q : ι → Population N d T) (v : Population N d T),
      (∀ i, (G i).Evolution P T (q i)) ∧
      (∀ i, MomentControl P (shiftFactor K T L.σ) (q i)) ∧
      L.Estimates P T v ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) ∧
      PopulationLimit U q v := by
  have hk (i) : ((G i).production N T).Envelope K := by rw [he]; exact hK
  choose q V hq hm hc ha hy using fun i => (G i).moment_approach P hT (hk i)
  let W := U.bind V
  have hb := (L.conditional_balance P hT).restrict_mass
  have hf (c : ℝ) (w : TimeWeight T) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u in (W : Filter (Trial (region N d T) (Axis N d))),
        massResidual c u.toState + (L.production N T).penalty P.S w u.toState ≤ ε := by
    change ∀ᶠ i in (U : Filter ι), ∀ᶠ u in (V i : Filter (Trial (region N d T) (Axis N d))), _
    refine Eventually.of_forall fun i => ?_
    obtain ⟨y,ht⟩ := ((G i).conditional_balance P hT).mass c
    filter_upwards [hy i y w ε hε] with u hu
    rw [ht,he] at hu
    exact hu
  obtain ⟨B,hB⟩ := hb.control W (fun y => hf y.1 y.2 1 one_pos)
  obtain ⟨v,hv,hcv⟩ := Control.limit (U := W) hB
  have hdom : ∀ᶠ u in (W : Filter (Trial (region N d T) (Axis N d))),
      Gradient u.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant u.toState) := by
    change ∀ᶠ i in (U : Filter ι), ∀ᶠ u in (V i : Filter (Trial (region N d T) (Axis N d))), _
    exact Eventually.of_forall ha
  obtain ⟨hg,hs⟩ := hb.domain.closed hcv hdom
  have hl : PopulationLimit U q v := by
    intro F hF
    exact tendsto_of_bind (V := V) (f := fun u => F u.toState)
      (fun i => hF.tendsto (hc i)) (hF.tendsto hcv)
  have ht := hl.mass hT P G (fun i => (hq i).equation)
  refine ⟨q,v,hq,?_,⟨hv,hg,ht,?_⟩,
    fun hx => (hs hx).exchangeable P,hl⟩
  · intro i
    have hσ : (G i).σ = L.σ := congrArg Production.σ (he i)
    rw [← hσ]
    exact hm i
  refine (L.production N T).recover hT hv fun w => ?_
  apply (((L.production N T).penalty_functional P.S w).lower hcv).nonpos
  intro ε hε
  simpa only [massResidual,zero_mul,zero_add,id_eq] using hf 0 w ε hε

end System

end

end Existence

end JabinWang
