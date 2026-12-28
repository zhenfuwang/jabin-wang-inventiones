import JabinWang.MomentSingle

/-!
# The enlarged convex feasibility problem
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

/-- The empty family recovers the original particle and entropy tests. -/
def withMoments (K : ℝ) (y : (Test N d T × TimeWeight T) × MomentBatch N d)
    (v : Population N d T) :=
  Balance.constraint P.S (L.production N T) (L.residual P) y.1 v +
    y.2.gap P (shiftFactor K T L.σ) v

theorem moment_problem (hT : 0 ≤ T) (hK : (L.production N T).Envelope K) :
    Problem (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v))
      (L.withMoments (T := T) P K) := by
  have h := (L.conditional_balance P hT).problem
  refine ⟨h.domain,fun y => (h.functional y.1).add
    (y.2.observable P (shiftFactor K T L.σ) T).functional,?_,?_,
    fun y => y.2.feasible P L hT hK y.1.1 y.1.2,?_⟩
  · intro y z
    obtain ⟨t,ht⟩ := h.add y.1 z.1
    refine ⟨(t,y.2.add z.2),fun u => ?_⟩
    simp only [withMoments,ht,MomentBatch.gap_add]
    ring
  · intro y a ha
    obtain ⟨t,ht⟩ := h.scale y.1 a ha
    refine ⟨(t,y.2.scale ha),fun u => ?_⟩
    simp only [withMoments,ht,MomentBatch.gap_scale,mul_add]
  intro l hl
  refine h.control l fun y => ?_
  simpa only [withMoments,MomentBatch.gap_empty,add_zero] using
    hl (y,MomentBatch.empty N d)

/-- Separation gives a *single* evolution satisfying the moment
inequalities for all choices of label, shift and bounded potential.
Keep the trial filter for a second compactness argument. -/
theorem moment_approach (hT : 0 ≤ T) (hK : (L.production N T).Envelope K) :
    ∃ (q : Population N d T) (V : Ultrafilter (Trial (region N d T) (Axis N d))),
      L.Evolution P T q ∧ MomentControl P (shiftFactor K T L.σ) q ∧
      Converges (region N d T) V Trial.toState q ∧
      (∀ᶠ u in (V : Filter (Trial (region N d T) (Axis N d))),
        Gradient u.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant u.toState)) ∧
      ∀ y w ε, 0 < ε → ∀ᶠ u in (V : Filter (Trial (region N d T) (Axis N d))),
        L.residual P y u.toState + (L.production N T).penalty P.S w u.toState ≤ ε := by
  have h := L.conditional_balance P hT
  obtain ⟨y₀,_⟩ := h.mass 0
  haveI : Nonempty ((Test N d T × TimeWeight T) × MomentBatch N d) :=
    ⟨((y₀,TimeWeight.constant T le_rfl zero_lt_one),MomentBatch.empty N d)⟩
  obtain ⟨q,V,hq,⟨hg,_⟩,hc,hv,ha,he⟩ := (L.moment_problem P hT hK).approach
  have ht (y) (W : MomentBatch N d) :
      L.residual P y q + W.gap P (shiftFactor K T L.σ) q ≤ 0 := by
    apply remove_shift (B := (∫ z, (L.production N T).value q z ∂region N d T) - P.S)
    intro b hb
    rw [← (L.production N T).penalty_zero P.S hq hb,add_right_comm]
    exact hc ((y,TimeWeight.constant T le_rfl hb),W)
  have hn (y) : L.residual P y q ≤ 0 := by
    simpa only [MomentBatch.gap_empty,add_zero] using ht y (MomentBatch.empty N d)
  have hr (y) : L.residual P y q = 0 := by
    obtain ⟨t,ht'⟩ := h.mul y (-1)
    have hh := hn t
    rw [ht',neg_one_mul] at hh
    exact le_antisymm (hn y) (neg_nonpos.mp hh)
  have hp (w : TimeWeight T) : (L.production N T).penalty P.S w q ≤ 0 := by
    simpa only [withMoments,Balance.constraint,hr,zero_add,MomentBatch.gap_empty,add_zero] using
      hc ((y₀,w),MomentBatch.empty N d)
  refine ⟨q,V,⟨hq,hg,hr,L.mass_ae P hT hr,(L.production N T).recover hT hq hp⟩,?_,hv,ha,?_⟩
  · intro m
    simpa only [hr,zero_add,MomentBatch.gap_single] using ht y₀ (MomentBatch.single m)
  intro y w ε hε
  simpa only [withMoments,Balance.constraint,MomentBatch.gap_empty,add_zero] using
    he ((y,w),MomentBatch.empty N d) ε hε

end System

end

end Existence

end JabinWang
