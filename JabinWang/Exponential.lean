import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Exponential estimates for multi-index counts

These are the binomial estimate in Lemma 6 and the last step of (49) in
Lemma 9 of Jabin and Wang. We use a single term of the exponential series
in place of Stirling's formula.
-/

namespace JabinWang

/-- Lemma 6 with the denominator cleared. This also holds for `p = 0`,
which occurs when applying it to the integer half of a tuple's length. -/
theorem choose_mul_pow_le_exp (q p : ℕ) :
    (q.choose p : ℝ) * (p : ℝ) ^ p ≤ Real.exp p * (q : ℝ) ^ p := by
  calc
    _ ≤ ((q : ℝ) ^ p / p.factorial) * (p : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div p q) (by positivity)
    _ = ((p : ℝ) ^ p / p.factorial) * (q : ℝ) ^ p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp p (Nat.cast_nonneg p) p) (by positivity)

/-- Lemma 6. The upper bound does not require `p ≤ q`. -/
theorem choose_le_exp_div (q p : ℕ) (hp : 1 ≤ p) :
    (q.choose p : ℝ) ≤ Real.exp p * (q : ℝ) ^ p / (p : ℝ) ^ p :=
  (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp) p)).mpr (choose_mul_pow_le_exp q p)

/-- The last inequality of (49). Only the left side uses natural division. -/
theorem floor_bound_le_exp {q p : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (↑(p / 2 * q.choose (p / 2) * (p / 2) ^ p) : ℝ) ≤
      ((p : ℝ) / 2) * Real.exp ((p : ℝ) / 2) * (q : ℝ) ^ ((p : ℝ) / 2) *
        ((p : ℝ) / 2) ^ ((p : ℝ) / 2) := by
  let m := p / 2
  let t := (p : ℝ) / 2
  have hmp : m ≤ p := Nat.div_le_self p 2
  have hmt : (m : ℝ) ≤ t := by
    simpa [m, t] using (Nat.cast_div_le (α := ℝ) (m := p) (n := 2))
  have ht : 0 < t := half_pos (Nat.cast_pos.mpr hp)
  have htq : t ≤ (q : ℝ) :=
    (half_le_self (Nat.cast_nonneg p)).trans (Nat.cast_le.mpr hpq)
  -- For odd p, transfer the extra half-power from the smaller base t to q.
  have hbal : (q : ℝ) ^ m * (m : ℝ) ^ (p - m) ≤ (q : ℝ) ^ t * t ^ t := by
    have hsplit : ((p - m : ℕ) : ℝ) = t - m + t := by
      rw [Nat.cast_sub hmp]
      unfold t
      ring
    calc
      _ ≤ (q : ℝ) ^ m * t ^ (p - m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmt _) (by positivity)
      _ = (q : ℝ) ^ m * (t ^ (t - m) * t ^ t) := by
        rw [← Real.rpow_natCast t (p - m), hsplit, Real.rpow_add ht]
      _ ≤ (q : ℝ) ^ m * ((q : ℝ) ^ (t - m) * t ^ t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ht.le htq (sub_nonneg.mpr hmt)) (by positivity)) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_natCast (q : ℝ) m,
          ← Real.rpow_add (ht.trans_le htq), add_comm (m : ℝ), sub_add_cancel]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  change (m : ℝ) * (q.choose m : ℝ) * (m : ℝ) ^ p ≤ t * Real.exp t * (q : ℝ) ^ t * t ^ t
  calc
    _ = (m : ℝ) * ((q.choose m : ℝ) * (m : ℝ) ^ m) * (m : ℝ) ^ (p - m) := by
      rw [← mul_assoc, mul_assoc _ ((m : ℝ) ^ m), ← pow_add, Nat.add_sub_of_le hmp]
    _ ≤ (m : ℝ) * (Real.exp m * (q : ℝ) ^ m) * (m : ℝ) ^ (p - m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (choose_mul_pow_le_exp q m) (by positivity)) (by positivity)
    _ = (m : ℝ) * Real.exp m * ((q : ℝ) ^ m * (m : ℝ) ^ (p - m)) := by
      simp only [mul_assoc]
    _ ≤ t * Real.exp t * ((q : ℝ) ^ t * t ^ t) :=
      mul_le_mul (mul_le_mul hmt (Real.exp_monotone hmt) (Real.exp_pos _).le ht.le)
        hbal (by positivity) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end JabinWang
