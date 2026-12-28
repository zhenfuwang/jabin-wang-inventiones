import JabinWang.ShiftedMoment

/-!
# Linear tests for controlling unbounded currents in the particle construction
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

/-- The coefficient is bounded, with a normalized quadratic form
bound. Later truncation removes the boundedness of the coefficient. -/
structure MomentTest (N d : ℕ) where
  i : Fin N
  k : Cell d → ℝ
  bounded : MemLp k ⊤ (torusVolume d)
  form : FormBound k 1
  R : ℝ
  shift : 1 ≤ R

namespace MomentTest

variable (m : MomentTest N d) (P : Initial N d) (δ : ℝ)

def gap (v : Population N d T) :=
  δ * ((∫ z, v.p z * |m.k (z.2 m.i)| ∂region N d T) -
    m.R * T * (∫ y, |m.k y| ∂torusVolume d)) - P.shifted m.R

theorem observable (T : ℝ) : Observable (m.gap (T := T) P δ) := by
  have hk : MemLp (fun z => |m.k (z.2 m.i)|) ⊤ (region N d T) := lift_top m.bounded.norm m.i
  exact (((Observable.density hk).sub (Observable.const _)).mul δ).sub (Observable.const _)

theorem trial (D : ShiftTrial N d T) (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    m.gap P δ D.witness.toState ≤
      δ * (∫ z, D.unitCost m.R z ∂region N d T) - P.shifted m.R :=
  sub_le_sub (mul_le_mul_of_nonneg_left
    (D.moment hT (zero_lt_one.trans_le m.shift) m.form m.bounded m.i) hδ) le_rfl

end MomentTest

/-- A common bound, with a constant independent of the shift, the
label and the observed coefficient. -/
def MomentControl (P : Initial N d) (δ : ℝ) (v : Population N d T) : Prop :=
  ∀ m : MomentTest N d, m.gap P δ v ≤ 0

structure MomentBatch (N d : ℕ) where
  I : Type
  finite : Fintype I
  term : I → MomentTest N d
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i

attribute [instance] MomentBatch.finite

namespace MomentBatch

variable (W : MomentBatch N d)

def mixture : ShiftMix :=
  ⟨W.I,W.finite,fun i => (W.term i).R,fun i => (W.term i).shift,W.weight,W.nonneg⟩

def gap (P : Initial N d) (δ : ℝ) (v : Population N d T) :=
  ∑ i, W.weight i * (W.term i).gap P δ v

theorem observable (P : Initial N d) (δ T : ℝ) : Observable (W.gap (T := T) P δ) :=
  Observable.sum _ fun i => ((W.term i).observable P δ T).mul (W.weight i)

end MomentBatch

end

end Existence

end JabinWang
