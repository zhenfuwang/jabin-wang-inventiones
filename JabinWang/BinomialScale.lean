import JabinWang.WeightedPairs

/-!
# Finite sample estimates for the coefficients of the support expansion
-/

namespace JabinWang

variable {N M p q : ℕ}

/-- Probability that q draws from N labels have no repetitions. -/
noncomputable def distinctFraction (N q : ℕ) : ℝ := N.descFactorial q / (N : ℝ) ^ q

theorem distinctFraction_nonneg (N q : ℕ) : 0 ≤ distinctFraction N q := by
  unfold distinctFraction
  positivity

theorem distinctFraction_le_one (N q : ℕ) : distinctFraction N q ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow N q

theorem distinctFraction_succ (N q : ℕ) :
    distinctFraction N (q + 1) = ((N - q : ℕ) : ℝ) / N * distinctFraction N q := by
  rw [distinctFraction,distinctFraction,Nat.descFactorial_succ,Nat.cast_mul,pow_succ,
    div_mul_div_comm,mul_comm ((N : ℝ) ^ q)]

/-- A bound uniform even when there are fewer labels than draws. -/
theorem distinctFraction_error (hN : 0 < N) (q : ℕ) :
    N * (1 - distinctFraction N q) ≤ (q : ℝ) ^ 2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  induction q with
  | zero => simp [distinctFraction]
  | succ q ih =>
    have hq : (N : ℝ) ≤ ((N - q : ℕ) : ℝ) + q := by exact_mod_cast
      (show N ≤ N - q + q by omega)
    calc
      _ = N * (1 - distinctFraction N q) +
          ((N : ℝ) - ((N - q : ℕ) : ℝ)) * distinctFraction N q := by
        rw [distinctFraction_succ]
        field_simp
        ring
      _ ≤ (q : ℝ) ^ 2 + q := add_le_add ih
        ((mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) - ((N - q : ℕ) : ℝ) ≤ q)
          (distinctFraction_nonneg _ _)).trans (mul_le_of_le_one_right (by positivity)
            (distinctFraction_le_one _ _)))
      _ ≤ _ := by push_cast; nlinarith

theorem distinctFraction_half (hM : 0 < M) (h : 2 * q ^ 2 ≤ M) :
    1 ≤ 2 * distinctFraction M q := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hh : 2 * (q : ℝ) ^ 2 ≤ M := by exact_mod_cast h
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith [distinctFraction_error hM q]

noncomputable def binomialScale (N p q : ℕ) : ℝ := N.choose q / (N : ℝ) ^ p

theorem binomialScale_nonneg (N p q : ℕ) : 0 ≤ binomialScale N p q := by
  unfold binomialScale
  positivity

theorem binomialScale_top (N p : ℕ) :
    binomialScale N p p = distinctFraction N p / p.factorial := by
  have hf : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr p.factorial_pos
  rw [binomialScale,distinctFraction,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,div_right_comm,mul_div_cancel_left₀ _ hf.ne']

theorem binomialScale_lower_eq (hN : 0 < N) (q k : ℕ) :
    N * binomialScale N (q + k + 1) q =
      distinctFraction N q / (q.factorial * (N : ℝ) ^ k) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf : (0 : ℝ) < q.factorial := Nat.cast_pos.mpr q.factorial_pos
  rw [binomialScale,distinctFraction,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,pow_succ,pow_add]
  field_simp

/-- At any order below p, compare the scaled term with its value at
a single smaller sample size M shared by all such orders. -/
theorem binomialScale_lower_le (hM : 0 < M) (hMN : M ≤ N) (hq : q < p)
    (h : 2 * q ^ 2 ≤ M) :
    N * binomialScale N p q ≤ 2 * M * binomialScale M p q := by
  obtain ⟨k,hk⟩ : ∃ k, p = q + k + 1 := ⟨p - q - 1,by omega⟩
  rw [hk,mul_assoc,binomialScale_lower_eq (hM.trans_le hMN),binomialScale_lower_eq hM,
    ← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (by norm_num) (distinctFraction_nonneg _ _))
    ((distinctFraction_le_one N q).trans (distinctFraction_half hM h))
    (mul_pos (Nat.cast_pos.mpr q.factorial_pos) (pow_pos (Nat.cast_pos.mpr hM) _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hMN) _)
      (by positivity))

end JabinWang
