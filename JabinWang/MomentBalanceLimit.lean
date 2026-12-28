import JabinWang.MomentBalance
import JabinWang.GradientPairing

/-!
# Compactness with simultaneous moment control
-/

namespace JabinWang

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {T K : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : System d E} {P : Initial N d} {R : Test N d T → Population N d T → ℝ}

namespace MomentBalance

open Balance

/-- All systems have the same entropy production. In addition to the
weak convergence of the populations, the compactness argument supplies
a positive moment coefficient common to the entire family. -/
theorem cluster (L : System d E) (P : Initial N d) {ι : Type*} (U : Ultrafilter ι)
    (hT : 0 ≤ T) (G : ι → System d E)
    (he : ∀ i, (G i).production N T = L.production N T)
    {S : ι → Test N d T → Population N d T → ℝ}
    (b : ∀ i, MomentBalance (G i) P (S i) K) :
    ∃ (q : ι → Population N d T) (v : Population N d T),
      (∀ i, (G i).Estimates P T (q i) ∧ ∀ u, S i u (q i) = 0) ∧
      (∀ i, MomentControl P (shiftFactor K T L.σ) (q i)) ∧
      L.Estimates P T v ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) ∧
      PopulationLimit U q v ∧ GradientPairing U q ∧
      (∀ i, ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P (q i)) T) := by
  choose q V hq hm hc ha hy using fun i => (b i).approach
  let W := U.bind V
  have hb := (L.conditional_balance P hT).restrict_mass
  have hf (c : ℝ) (w : TimeWeight T) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u in (W : Filter (Trial (region N d T) (Axis N d))),
        massResidual c u.toState + (L.production N T).penalty P.S w u.toState ≤ ε := by
    change ∀ᶠ i in (U : Filter ι), ∀ᶠ u in (V i : Filter (Trial (region N d T) (Axis N d))), _
    refine Eventually.of_forall fun i => ?_
    obtain ⟨y,ht⟩ := (b i).balance.mass c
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
  have ht : ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1 := by
    refine System.mass_of_time hT fun r hr ht => ?_
    let u := Test.time N d hr ht
    rw [← L.residual_time P hr ht]
    refine tendsto_nhds_unique_of_eventuallyEq (hl _ (L.residual_observable P u))
      tendsto_const_nhds (Eventually.of_forall fun i => ?_)
    have h := (hq i).2 u
    dsimp only [u] at h ⊢
    rw [(b i).temporal] at h
    rwa [System.residual_time]
  refine ⟨q,v,hq,?_,⟨hv,hg,ht,?_⟩,
    fun hx => (hs hx).exchangeable P,hl,hB.gradient_pairing hc,
    fun i hx => (((b i).balance.domain.closed (hc i) (ha i)).2 hx).exchangeable P⟩
  · intro i
    have hσ : (G i).σ = L.σ := congrArg Production.σ (he i)
    rw [← hσ]
    exact hm i
  refine (L.production N T).recover hT hv fun w => ?_
  apply (((L.production N T).penalty_functional P.S w).lower hcv).nonpos
  intro ε hε
  simpa only [massResidual,zero_mul,zero_add,id_eq] using hf 0 w ε hε

end MomentBalance

end

end Existence

end JabinWang
