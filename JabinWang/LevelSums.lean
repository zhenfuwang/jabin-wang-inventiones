import JabinWang.LevelStep

/-!
# Finite sums of cutoff functions

A staircase of mesh a underestimates the absolute value by at most
a. The sum of the smooth cutoffs exceeds the absolute value by at
most a. Their derivatives are supported in mutually disjoint bands.
-/

namespace JabinWang.Level
open Set Finset Real

variable {a C : ℝ}

noncomputable def stair (a : ℝ) (k : ℕ) (x : ℝ) :=
  if ((k : ℝ) + 1) * a ≤ |x| then a else 0

theorem stair_nonneg (ha : 0 < a) (k : ℕ) (x : ℝ) : 0 ≤ stair a k x := by
  unfold stair
  split <;> positivity

theorem stair_sum (ha : 0 < a) {n : ℕ} {x : ℝ} (hx : |x| ≤ (n : ℝ) * a) :
    |x| ≤ a + ∑ k ∈ range n, stair a k x := by
  induction n with
  | zero => simp at hx; simp [hx, ha.le]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases ht : |x| ≤ (n : ℝ) * a
    · exact (ih ht).trans (by linarith [stair_nonneg ha n x])
    have he (k) (hk : k ∈ range n) : stair a k x = a := by
      have hl : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
      exact if_pos ((mul_le_mul_of_nonneg_right hl ha.le).trans (not_le.mp ht).le)
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
    push_cast at hx
    linarith [stair_nonneg ha n x]

theorem band_sum (ha : 0 < a) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, |band a k x| ≤ |x| + a := by
  induction n with
  | zero => simpa using add_nonneg (abs_nonneg x) ha.le
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_total |x| ((n : ℝ) * a) with h | h
    · rwa [band_small ha h, abs_zero, add_zero]
    have hb : (∑ k ∈ range n, |band a k x|) ≤ (n : ℝ) * a := by
      simpa using sum_le_sum (s := range n) (fun k _ => band_le ha k x)
    exact add_le_add (hb.trans h) (band_le ha n x)

theorem band_deriv_abs (ha : 0 < a) (k : ℕ) (x : ℝ) :
    |deriv (band a k) x| = |deriv step (|x| / a - k)| := by
  rw [band_deriv ha]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, step_left (sub_nonpos.mpr
      ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ha.le).trans (Nat.cast_nonneg k))),
      sub_zero]
  rw [abs_of_nonpos hx, step_left (sub_nonpos.mpr
    ((div_nonpos_of_nonpos_of_nonneg hx ha.le).trans (Nat.cast_nonneg k))), zero_sub, abs_neg]

theorem band_deriv_sum (ha : 0 < a) (hC : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C)
    (n : ℕ) (x : ℝ) : ∑ k ∈ range n, |deriv (band a k) x| ≤ C := by
  simp_rw [band_deriv_abs ha]
  let r := |x| / a
  by_cases h : ∃ k ∈ range n, r - k ∈ Ioo (0 : ℝ) 1
  · obtain ⟨k, hk, h₁, h₂⟩ := h
    rw [sum_eq_single_of_mem k hk]
    · exact hb _
    intro i _ hne
    change |deriv step (r - i)| = 0
    rcases lt_or_gt_of_ne hne with hi | hi
    · have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hi
      rw [step_right (by linarith), abs_zero]
    have hi' : (k : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
    rw [step_left (by linarith), abs_zero]
  push Not at h
  refine le_trans (le_of_eq (sum_eq_zero fun k hk => ?_)) hC
  change |deriv step (r - k)| = 0
  by_cases hl : r - k ≤ 0
  · rw [step_left hl, abs_zero]
  rw [step_right (le_of_not_gt fun hu => h k hk ⟨not_le.mp hl, hu⟩), abs_zero]

end JabinWang.Level
