import JabinWang.Counting
import JabinWang.Exponential

/-!
# Lemma 9

Combine the cover by supports, monotonicity of the binomial coefficients
and the real exponential estimate. The exponents on the right are real
even when the length of the word is odd.
-/

namespace JabinWang

/-- Lemma 9, equation (49), from the effective set to its exponential bound. -/
theorem card_effective_le_exp {q p : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ((effective q p).card : ℝ) ≤
      ((p : ℝ) / 2) * Real.exp ((p : ℝ) / 2) * (q : ℝ) ^ ((p : ℝ) / 2) *
        ((p : ℝ) / 2) ^ ((p : ℝ) / 2) := by
  have h := (card_effective_le_sum q hp).trans (sum_le_floor_bound hpq)
  exact (Nat.cast_le.mpr h).trans (floor_bound_le_exp hp hpq)

end JabinWang
