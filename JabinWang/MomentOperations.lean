import JabinWang.MomentConstraint

/-!
# Addition, scaling and testing of a finite family of moment constraints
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

def empty (N d : ℕ) : MomentBatch N d :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim⟩

def single (m : MomentTest N d) : MomentBatch N d :=
  ⟨Unit,inferInstance,fun _ => m,fun _ => 1,fun _ => zero_le_one⟩

def add : MomentBatch N d where
  I := W.I ⊕ V.I
  finite := inferInstance
  term := Sum.elim W.term V.term
  weight := Sum.elim W.weight V.weight
  nonneg := by
    intro i
    cases i with
    | inl i => exact W.nonneg i
    | inr i => exact V.nonneg i

def scale (ha : 0 < a) : MomentBatch N d :=
  ⟨W.I,W.finite,W.term,fun i => a * W.weight i,
    fun i => mul_nonneg ha.le (W.nonneg i)⟩

theorem gap_empty (δ : ℝ) (v : Population N d T) :
    (empty N d).gap P δ v = 0 := by simp [gap,empty]

theorem gap_single (m : MomentTest N d) (δ : ℝ) (v : Population N d T) :
    (single m).gap P δ v = m.gap P δ v := by simp [gap,single]

theorem gap_add (δ : ℝ) (v : Population N d T) :
    (W.add V).gap P δ v = W.gap P δ v + V.gap P δ v := by
  simp [gap,add,Fintype.sum_sum_type]

theorem gap_scale (ha : 0 < a) (δ : ℝ) (v : Population N d T) :
    (W.scale ha).gap P δ v = a * W.gap P δ v := by
  simp only [gap,scale,Finset.mul_sum,mul_assoc]

def trial (u : Test N d T) (h : TimeWeight T) (K : ℝ) : ShiftTrial N d T :=
  ⟨u,h,W.mixture,shiftRate K⟩

theorem trial_gap (hT : 0 ≤ T) (hδ : 0 ≤ δ) (u : Test N d T) (h : TimeWeight T) (K : ℝ) :
    let D := W.trial u h K
    W.gap P δ D.witness.toState ≤ δ * (∫ z, D.shiftedCost z ∂region N d T) -
      ∑ i, D.M.c i * P.shifted (D.M.R i) := by
  intro D
  rw [D.cost_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold gap
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left ((W.term i).trial P δ D hT hδ) (W.nonneg i)).trans_eq ?_
  rw [mul_sub,mul_left_comm (W.weight i) δ]
  rfl

end MomentBatch

end

end Existence

end JabinWang
