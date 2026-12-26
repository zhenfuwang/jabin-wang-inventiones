import JabinWang.Exponential

/-!
# Normalizing the moment expansion

Section 4 bounds the number of surviving terms by counting supports at low
orders and by counting all words at high orders. With the fixed-size cover
for supports, the two estimates give a common geometric bound.
-/

namespace JabinWang

/-- If at most `c` words of length `2 * k` contribute, each with magnitude at most
`B ^ (2 * k)`, this bounds the normalized contribution at order `k`. The case
`k = 0` includes the constant term of the exponential series. -/
theorem normalized_count_le {N k c : ℕ} {B : ℝ} (hN : 0 < N) (hB : 0 ≤ B)
    (hsmall : k ≤ N → c ≤ N.choose k * k ^ (2 * k)) (hfull : c ≤ N ^ (2 * k)) :
    ((c : ℝ) * B ^ (2 * k)) / ((N : ℝ) ^ k * k.factorial) ≤
      ((Real.exp 1 * B) ^ 2) ^ k := by
  have hc : (c : ℝ) ≤ Real.exp k * (N : ℝ) ^ k * (k : ℝ) ^ k := by
    rcases le_total k N with h | h
    · calc
        _ ≤ (N.choose k : ℝ) * (k : ℝ) ^ (2 * k) := by exact_mod_cast hsmall h
        _ = (N.choose k : ℝ) * (k : ℝ) ^ k * (k : ℝ) ^ k := by
          rw [two_mul, pow_add, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (choose_mul_pow_le_exp N k) (by positivity)
    · calc
        _ ≤ (N : ℝ) ^ (2 * k) := by exact_mod_cast hfull
        _ = (N : ℝ) ^ k * (N : ℝ) ^ k := by rw [two_mul, pow_add]
        _ ≤ _ := mul_le_mul
          (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (Nat.cast_nonneg k)))
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) k) (by positivity) (by positivity)
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hk := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k)
  apply (div_le_iff₀ (mul_pos (pow_pos (Nat.cast_pos.mpr hN) k) hf)).mpr
  calc
    _ ≤ Real.exp k * (N : ℝ) ^ k * (Real.exp k * k.factorial) * B ^ (2 * k) :=
      mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hk (by positivity)))
        (by positivity)
    _ = _ := by
      rw [← pow_mul, mul_pow, pow_mul' (Real.exp 1), Real.exp_one_pow, sq]
      ac_rfl

end JabinWang
