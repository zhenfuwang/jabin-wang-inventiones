import JabinWang.Exponential
import JabinWang.RightWords

/-!
# The numerical estimate for Lemma 11

After covering the new labels of the right word by a fixed-size set, we
can count all words on at most `2 * k` labels. Factoring out `2 ^ (2 * k)`
leaves a term of the exponential series at `k`.
-/

namespace JabinWang

private theorem choose_mul_word_pow_le (N k d : ℕ) :
    (N.choose d : ℝ) * (k : ℝ) ^ d ≤ Real.exp k * (N : ℝ) ^ d := by
  calc
    _ ≤ ((N : ℝ) ^ d / d.factorial) * (k : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div d N) (by positivity)
    _ = ((k : ℝ) ^ d / d.factorial) * (N : ℝ) ^ d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) d) (by positivity)

/-- The powers of `N` and `k` in Lemma 11 with the constant `4 * exp 1`. -/
theorem right_word_estimate {N k m : ℕ} (hk : 1 ≤ k) (hkN : 2 * k ≤ N)
    (hm : m ≤ 2 * k) :
    (↑(N.choose ((2 * k - m) / 2) * (2 * k) ^ (2 * k)) : ℝ) ≤
      (4 * Real.exp 1) ^ k * (N : ℝ) ^ ((k : ℝ) - (m : ℝ) / 2) *
        (k : ℝ) ^ ((k : ℝ) + (m : ℝ) / 2) := by
  let d := (2 * k - m) / 2
  let t := (k : ℝ) - (m : ℝ) / 2
  have hd : d ≤ 2 * k := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hdt : (d : ℝ) ≤ t := by
    calc
      _ ≤ ((2 * k - m : ℕ) : ℝ) / (↑(2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = t := by
        rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
        unfold t
        ring
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  -- When m is odd, transfer the extra half-power of k to the larger base N.
  have hbal : (N : ℝ) ^ d * (k : ℝ) ^ (2 * k - d) ≤
      (N : ℝ) ^ t * (k : ℝ) ^ ((k : ℝ) + (m : ℝ) / 2) := by
    have hsplit : ((2 * k - d : ℕ) : ℝ) = t - d + ((k : ℝ) + (m : ℝ) / 2) := by
      rw [Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat]
      unfold t
      ring
    calc
      _ = (N : ℝ) ^ d * ((k : ℝ) ^ (t - d) * (k : ℝ) ^ ((k : ℝ) + (m : ℝ) / 2)) := by
        rw [← Real.rpow_natCast (k : ℝ) (2 * k - d), hsplit, Real.rpow_add hk']
      _ ≤ (N : ℝ) ^ d * ((N : ℝ) ^ (t - d) * (k : ℝ) ^ ((k : ℝ) + (m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hk'.le hkN' (sub_nonneg.mpr hdt)) (by positivity)) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_natCast (N : ℝ) d,
          ← Real.rpow_add (hk'.trans_le hkN'), add_comm (d : ℝ), sub_add_cancel]
  have hpow : (2 * (k : ℝ)) ^ (2 * k) =
      (4 : ℝ) ^ k * ((k : ℝ) ^ d * (k : ℝ) ^ (2 * k - d)) := by
    rw [mul_pow, ← pow_add, Nat.add_sub_of_le hd, pow_mul (2 : ℝ)]
    norm_num
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (4 : ℝ) ^ k * ((N.choose d : ℝ) * (k : ℝ) ^ d) * (k : ℝ) ^ (2 * k - d) := by
      rw [hpow]
      unfold d
      ac_rfl
    _ ≤ (4 : ℝ) ^ k * (Real.exp k * (N : ℝ) ^ d) * (k : ℝ) ^ (2 * k - d) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (choose_mul_word_pow_le N k d) (by positivity)) (by positivity)
    _ = (4 * Real.exp 1) ^ k * ((N : ℝ) ^ d * (k : ℝ) ^ (2 * k - d)) := by
      rw [mul_pow, Real.exp_one_pow]
      ac_rfl
    _ ≤ _ := by
      rw [mul_assoc ((4 * Real.exp 1) ^ k) ((N : ℝ) ^ t)]
      exact mul_le_mul_of_nonneg_left hbal (by positivity)

/-- Lemma 11 for an arbitrary left word. The bound applies already for `2k ≤ N`. -/
theorem card_rightWords_le_exp {N k : ℕ} (I : MultiIndex N (2 * k))
    (hk : 1 ≤ k) (hkN : 2 * k ≤ N) :
    ((rightWords I).card : ℝ) ≤
      (4 * Real.exp 1) ^ k * (N : ℝ) ^ ((k : ℝ) - (singletonCount I : ℝ) / 2) *
        (k : ℝ) ^ ((k : ℝ) + (singletonCount I : ℝ) / 2) := by
  have hm : singletonCount I ≤ 2 * k := by
    have := (show Compatible I I from fun b => by omega).new_labels_le
    omega
  exact (Nat.cast_le.mpr (card_rightWords_le I hkN)).trans (right_word_estimate hk hkN hm)

end JabinWang
