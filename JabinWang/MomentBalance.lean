import JabinWang.MomentSingle

/-!
# A common moment problem for different weak equations
-/

namespace JabinWang

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {T K : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : System d E} {P : Initial N d} {R : Test N d T → Population N d T → ℝ}

/-- The entropy production and the initial law determine the moment budget.
The weak residual can include any drift for which the mixed trials work. -/
structure MomentBalance (L : System d E) (P : Initial N d)
    (R : Test N d T → Population N d T → ℝ) (K : ℝ) : Prop where
  balance : Balance P.S (L.production N T)
    (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v)) R
  temporal : ∀ {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (ht : r T = 0) (v : Population N d T),
    R (Test.time N d hr ht) v = r 0 + ∫ z, v.p z * deriv r z.1 ∂region N d T
  feasible : ∀ (W : MomentBatch N d) (u : Test N d T) (h : TimeWeight T),
    ∃ v : Trial (region N d T) (Axis N d),
      (Gradient v.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v.toState)) ∧
      R u v.toState + (L.production N T).penalty P.S h v.toState +
        W.gap P (shiftFactor K T L.σ) v.toState ≤ 0

namespace MomentBalance

theorem mass_ae (b : MomentBalance L P R K) {v : Population N d T} (h : ∀ u, R u v = 0) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1 := by
  refine System.mass_of_time b.balance.time fun r hr ht => ?_
  rw [← b.temporal hr ht]
  exact h _

/-- The empty family recovers the original particle and entropy tests. -/
def constraints (L : System d E) (P : Initial N d)
    (R : Test N d T → Population N d T → ℝ) (K : ℝ) (y : (Test N d T × TimeWeight T) × MomentBatch N d)
    (v : Population N d T) :=
  Balance.constraint P.S (L.production N T) R y.1 v +
    y.2.gap P (shiftFactor K T L.σ) v

theorem problem (b : MomentBalance L P R K) :
    Problem (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v))
      (constraints L P R K) := by
  have h := b.balance.problem
  refine ⟨h.domain,fun y => (h.functional y.1).add
    (y.2.observable P (shiftFactor K T L.σ) T).functional,?_,?_,
    fun y => b.feasible y.2 y.1.1 y.1.2,?_⟩
  · intro y z
    obtain ⟨t,ht⟩ := h.add y.1 z.1
    refine ⟨(t,y.2.add z.2),fun u => ?_⟩
    simp only [constraints,ht,MomentBatch.gap_add]
    ring
  · intro y a ha
    obtain ⟨t,ht⟩ := h.scale y.1 a ha
    refine ⟨(t,y.2.scale ha),fun u => ?_⟩
    simp only [constraints,ht,MomentBatch.gap_scale,mul_add]
  intro l hl
  refine h.control l fun y => ?_
  simpa only [constraints,MomentBatch.gap_empty,add_zero] using
    hl (y,MomentBatch.empty N d)

/-- Separation gives a *single* evolution satisfying the moment
inequalities for all choices of label, shift and bounded potential.
Keep the trial filter for a second compactness argument. -/
theorem approach (b : MomentBalance L P R K) :
    ∃ (q : Population N d T) (V : Ultrafilter (Trial (region N d T) (Axis N d))),
      (L.Estimates P T q ∧ ∀ u, R u q = 0) ∧ MomentControl P (shiftFactor K T L.σ) q ∧
      Converges (region N d T) V Trial.toState q ∧
      (∀ᶠ u in (V : Filter (Trial (region N d T) (Axis N d))),
        Gradient u.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant u.toState)) ∧
      ∀ y w ε, 0 < ε → ∀ᶠ u in (V : Filter (Trial (region N d T) (Axis N d))),
        R y u.toState + (L.production N T).penalty P.S w u.toState ≤ ε := by
  have h := b.balance
  obtain ⟨y₀,_⟩ := h.mass 0
  haveI : Nonempty ((Test N d T × TimeWeight T) × MomentBatch N d) :=
    ⟨((y₀,TimeWeight.constant T le_rfl zero_lt_one),MomentBatch.empty N d)⟩
  obtain ⟨q,V,hq,⟨hg,_⟩,hc,hv,ha,he⟩ := b.problem.approach
  have ht (y) (W : MomentBatch N d) :
      R y q + W.gap P (shiftFactor K T L.σ) q ≤ 0 := by
    apply remove_shift (B := (∫ z, (L.production N T).value q z ∂region N d T) - P.S)
    intro b hb
    rw [← (L.production N T).penalty_zero P.S hq hb,add_right_comm]
    exact hc ((y,TimeWeight.constant T le_rfl hb),W)
  have hn (y) : R y q ≤ 0 := by
    simpa only [MomentBatch.gap_empty,add_zero] using ht y (MomentBatch.empty N d)
  have hr (y) : R y q = 0 := by
    obtain ⟨t,ht'⟩ := h.mul y (-1)
    have hh := hn t
    rw [ht',neg_one_mul] at hh
    exact le_antisymm (hn y) (neg_nonpos.mp hh)
  have hp (w : TimeWeight T) : (L.production N T).penalty P.S w q ≤ 0 := by
    simpa only [constraints,Balance.constraint,hr,zero_add,MomentBatch.gap_empty,add_zero] using
      hc ((y₀,w),MomentBatch.empty N d)
  refine ⟨q,V,⟨⟨hq,hg,b.mass_ae hr,(L.production N T).recover h.time hq hp⟩,hr⟩,?_,hv,ha,?_⟩
  · intro m
    simpa only [hr,zero_add,MomentBatch.gap_single] using ht y₀ (MomentBatch.single m)
  intro y w ε hε
  simpa only [constraints,Balance.constraint,MomentBatch.gap_empty,add_zero] using
    he ((y,w),MomentBatch.empty N d) ε hε

end MomentBalance

end

end Existence

end JabinWang
