import JabinWang.ScoreRowsCenter

/-!
# A bounded doubly centered interaction

The transposed score fluctuation leaves a scalar interaction. Centering
its first factor row by row and subtracting the column means gives both
cancellations. The uniform bound involves only the first derivatives.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset

variable {d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G K : ℝ}

namespace Slice

theorem reverse_row (h : Slice D r c G) (hv : PairMatrix D K) (k) :
    Measurable (Function.uncurry (rowFluctuation (law r) (reversed D r k))) ∧
    (∀ x y, |rowFluctuation (law r) (reversed D r k) x y| ≤ 2 * (G / c * K)) ∧
    (∀ x, ∫ y, rowFluctuation (law r) (reversed D r k) x y ∂law r = 0) :=
  (h.rows hv).reverse_row k

theorem centered_meas (h : Slice D r c G) (hv : PairMatrix D K) :
    Measurable (Function.uncurry (centered D r)) :=
  (h.rows hv).centered_meas

theorem centered_bound (h : Slice D r c G) (hv : PairMatrix D K) (x y : Cell d) :
    |centered D r x y| ≤ 3 * (d : ℝ) ^ 2 * (G / c) ^ 2 * K :=
  (h.rows hv).centered_bound x y

theorem centered_cancellations (h : Slice D r c G) (hv : PairMatrix D K) :
    DoubleCentered (law r) (centered D r) :=
  (h.rows hv).centered_cancellations

end Slice
end JabinWang.FirstOrder
