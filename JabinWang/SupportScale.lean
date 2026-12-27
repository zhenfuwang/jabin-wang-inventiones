import JabinWang.BinomialScale

/-!
# Uniform estimates for the lower order blocks
-/

namespace JabinWang
open Finset

variable {N M p q : ℕ}

noncomputable def supportSum (N p : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ q ∈ range (p + 1), binomialScale N p q * u q

theorem abs_supportSum_le (N p : ℕ) (u : ℕ → ℝ) :
    |supportSum N p u| ≤ supportSum N p (fun q => |u q|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun q _ => ?_)
  rw [abs_mul,abs_of_nonneg (binomialScale_nonneg _ _ _)]

theorem supportSum_split (N p : ℕ) (u : ℕ → ℝ) :
    supportSum N p u = (∑ q ∈ range p, binomialScale N p q * u q)
      + distinctFraction N p * (u p / p.factorial) := by
  rw [supportSum,sum_range_succ,binomialScale_top,div_mul_eq_mul_div,mul_div_assoc]

variable {u : ℕ → ℝ} {H : ℝ}

theorem leading_le (hu : ∀ n : ℕ, 0 < n → supportSum n p (fun q => |u q|) ≤ H) :
    |u p / p.factorial| ≤ 2 * H := by
  let M := 2 * p ^ 2 + 1
  have hm : 0 < M := Nat.succ_pos _
  have hc := distinctFraction_half hm (Nat.le_succ (2 * p ^ 2))
  have hl := hu M hm
  rw [supportSum_split] at hl
  have hz : 0 ≤ ∑ q ∈ range p, binomialScale M p q * |u q| :=
    sum_nonneg fun _ _ => mul_nonneg (binomialScale_nonneg _ _ _) (abs_nonneg _)
  have hs : distinctFraction M p * (|u p| / p.factorial) ≤ H :=
    le_trans (le_add_of_nonneg_left hz) hl
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ p.factorial)]
  exact (le_mul_of_one_le_left (by positivity) hc).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by norm_num))

theorem lower_terms_le (hN : 0 < N) (h : 2 * p ^ 2 ≤ M) (hM : 0 < M)
    (hu : ∀ n : ℕ, 0 < n → supportSum n p (fun q => |u q|) ≤ H) :
    N * |∑ q ∈ range p, binomialScale N p q * u q| ≤ 2 * M * H := by
  have hl (n : ℕ) (hn : 0 < n) : ∑ q ∈ range p, binomialScale n p q * |u q| ≤ H := by
    have hx := hu n hn
    rw [supportSum_split] at hx
    exact (le_add_of_nonneg_right (mul_nonneg (distinctFraction_nonneg _ _)
      (by positivity : 0 ≤ |u p| / (p.factorial : ℝ)))).trans hx
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  simp_rw [abs_mul,abs_of_nonneg (binomialScale_nonneg _ _ _)]
  rcases le_total N M with hNM | hMN
  · exact mul_le_mul (by linarith [show (N : ℝ) ≤ M by exact_mod_cast hNM])
      (hl N hN) (sum_nonneg fun _ _ => mul_nonneg (binomialScale_nonneg _ _ _) (abs_nonneg _))
      (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl M hM) (by positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hp := mem_range.mp hq
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (binomialScale_lower_le hM hMN hp
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.le _)).trans h)) (abs_nonneg _)

/-- A geometric bound H for the absolute block sum costs only a
quadratic factor in p when controlling the error times N. -/
theorem supportSum_error (hN : 0 < N)
    (hu : ∀ n : ℕ, 0 < n → supportSum n p (fun q => |u q|) ≤ H) :
    N * |supportSum N p u - u p / p.factorial| ≤ (6 * (p : ℝ) ^ 2 + 2) * H := by
  let M := 2 * p ^ 2 + 1
  have hm : 0 < M := Nat.succ_pos _
  have hl := lower_terms_le hN (Nat.le_succ (2 * p ^ 2)) hm hu
  let a := u p / (p.factorial : ℝ)
  have he : N * |(1 - distinctFraction N p) * a| ≤ (p : ℝ) ^ 2 * (2 * H) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (distinctFraction_le_one N p)),← mul_assoc]
    exact mul_le_mul (distinctFraction_error hN p) (leading_le hu) (abs_nonneg _) (by positivity)
  rw [supportSum_split]
  change (N : ℝ) * |(_ + distinctFraction N p * a) - a| ≤ _
  rw [show ∀ z : ℝ, z + distinctFraction N p * a - a =
    z - (1 - distinctFraction N p) * a by intro z; ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add hl he).trans_eq ?_
  dsimp [M]
  push_cast
  ring

end JabinWang
