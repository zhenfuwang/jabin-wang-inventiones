import JabinWang.MomentOperations
import JabinWang.ExistenceSystemLimit

/-!
# A simultaneous trial for the particle balance and all selected moments
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

namespace MomentBatch

variable (W V : MomentBatch N d) (P : Initial N d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) {K : ℝ}

theorem single_test (hT : 0 ≤ T) (hK : (L.production N T).Envelope K)
    (u : Test N d T) (h : TimeWeight T) :
    let v := (W.trial u h K).witness.toState
    L.residual P u v + (L.production N T).penalty P.S h v +
      W.gap P (shiftFactor K T L.σ) v ≤ 0 := by
  let D := W.trial u h K
  have he := D.balance L P hT hK rfl
  have hh := W.trial_gap P hT (shiftFactor_pos K T L.positive).le u h K
  intro v
  refine (add_le_add le_rfl hh).trans ?_
  change L.residual P D.u D.witness.toState + (L.production N T).penalty P.S D.h D.witness.toState +
    (shiftFactor K T L.σ * (∫ z, D.shiftedCost z ∂region N d T) -
      ∑ i, D.M.c i * P.shifted (D.M.R i)) ≤ 0
  rwa [← add_sub_assoc,sub_nonpos]

/-- The mixed trial is invariant under every relabeling that leaves
its input test fixed, regardless of the labels used by the moment terms. -/
theorem average_fixed (u : Test N d T) (h : TimeWeight T) (K : ℝ) (e : Perm N) :
    Fixed (W.trial u.average h K).witness.toState e := by
  let D := W.trial u.average h K
  have hp (z) : D.density (shuffle d e z) = D.density z := by
    unfold ShiftTrial.density ShiftTrial.Y
    rw [show D.u = u.average from rfl,u.average_fixed]
    rfl
  refine ⟨hp,?_⟩
  intro i j z
  have he : (fun x => D.density (z.1,x ∘ e)) = fun x => D.density (z.1,x) :=
    funext fun x => hp (z.1,x)
  have hh := (D.joint z.1).project_partial e.toEmbedding i j z.2
  change jointPartial (e i) j (fun x => D.density (z.1,x ∘ e)) z.2 =
    jointPartial i j (fun x => D.density (z.1,x)) (z.2 ∘ e) at hh
  rw [he] at hh
  exact hh

theorem feasible (hT : 0 ≤ T) (hK : (L.production N T).Envelope K)
    (u : Test N d T) (h : TimeWeight T) :
    ∃ v : Trial (region N d T) (Axis N d),
      (Gradient v.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v.toState)) ∧
      L.residual P u v.toState + (L.production N T).penalty P.S h v.toState +
        W.gap P (shiftFactor K T L.σ) v.toState ≤ 0 := by
  by_cases hp : ExchangeableDensity (torusVolume d) P.p
  · let D := W.trial u.average h K
    have hf (e : Perm N) : Fixed D.witness.toState e := W.average_fixed u h K e
    refine ⟨D.witness,⟨D.gradient,fun _ => invariant_of_fixed (fun e => (hf e).1)⟩,?_⟩
    have he := L.residual_average P u D.witness.toState
      (fun e => L.residual_relabel (hf e) P hp u)
    rw [← he]
    exact W.single_test P L hT hK u.average h
  exact ⟨(W.trial u h K).witness,⟨(W.trial u h K).gradient,fun h => (hp h).elim⟩,
    W.single_test P L hT hK u h⟩

end MomentBatch

end

end Existence

end JabinWang
