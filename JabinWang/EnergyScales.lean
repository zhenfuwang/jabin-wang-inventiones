import JabinWang.EnergyLevels

/-!
# Dyadic cutoffs with uniformly summable squared amplitudes and slopes
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q a b A B C : ℝ}

def scale (a : ℝ) (n : ℕ) := (2:ℝ) ^ n * a

theorem scale_pos (ha : 0 < a) (n : ℕ) : 0 < scale a n := by unfold scale; positivity

theorem scale_zero (a : ℝ) : scale a 0 = a := by simp [scale]

theorem scale_succ (a : ℝ) (n : ℕ) : scale a (n+1) = 2 * scale a n := by
  unfold scale
  rw [pow_succ']
  ring

theorem scale_sep (ha : 0 < a) {j n : ℕ} (hj : j < n) : 2 * scale a j ≤ scale a n := by
  rw [← scale_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) ha.le

theorem scale_sum (a : ℝ) (n : ℕ) :
    ∑ j ∈ range n, scale a j ^ 2 ≤ scale a n ^ 2 := by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact sq_nonneg _
  | succ n ih =>
    rw [sum_range_succ,scale_succ]
    nlinarith

theorem band_sq_sum (ha : 0 < a) (x : ℝ) (n : ℕ) :
    ∑ j ∈ range n, band (scale a j) 1 x ^ 2 ≤ 2 * x ^ 2 := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_total |x| (scale a n) with h|h
    · rw [band_small (scale_pos ha n) (by simpa using h),zero_pow (by decide : 2 ≠ 0),add_zero]
      exact ih
    have he (j) : band (scale a j) 1 x ^ 2 ≤ scale a j ^ 2 :=
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (band_le (scale_pos ha j) _ x) 2)
    have hk := (pow_le_pow_left₀ (scale_pos ha n).le h 2).trans_eq (sq_abs _)
    have hb := (sum_le_sum (s := range n) fun j _ => he j).trans (scale_sum a n)
    linarith [he n]

theorem slope_sq_sum (ha : 0 < a) (hb : ∀ t, |deriv step t| ≤ C)
    (x : ℝ) (n : ℕ) :
    ∑ j ∈ range n, deriv (band (scale a j) 1) x ^ 2 ≤ C ^ 2 := by
  induction n with
  | zero => simp [sq_nonneg]
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_total |x| (scale a n) with h|h
    · rw [deriv_zero (scale_pos ha n) (Or.inl h),zero_pow (by decide : 2 ≠ 0),add_zero]
      exact ih
    have hz (j) (hj : j ∈ range n) : deriv (band (scale a j) 1) x ^ 2 = 0 := by
      rw [deriv_zero (scale_pos ha _) (Or.inr ((scale_sep ha (mem_range.mp hj)).trans h))]
      norm_num
    rw [sum_eq_zero hz,zero_add,← sq_abs,band_deriv_abs (scale_pos ha _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2

end EnergyTest

end

end JabinWang
