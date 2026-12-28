import JabinWang.EnergyLevels

/-!
# Summation with a one-half loss at the preceding level
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q a b A B C : ℝ}

theorem sum_decay {u v : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (h : ∀ j, u (j+1) ≤ u j / 2 + C * v j) (n : ℕ) :
    ∑ j ∈ range n, u j ≤ 2 * u 0 + 2 * C * ∑ j ∈ range n, v j := by
  have hs := sum_le_sum (s := range n) fun j _ => h j
  rw [sum_add_distrib,← Finset.sum_div,← mul_sum] at hs
  have he : (∑ j ∈ range n, u (j+1)) + u 0 = (∑ j ∈ range n, u j) + u n :=
    (sum_range_succ' u n).symm.trans (sum_range_succ u n)
  linarith [hu n]

end EnergyTest

end

end JabinWang
