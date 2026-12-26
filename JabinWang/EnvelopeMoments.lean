import Mathlib.MeasureTheory.Integral.Pi

/-!
# Moments of the kernel envelope

In Section 5 of Jabin and Wang, the pointwise supremum of the absolute
kernel over the second variable serves as a nonnegative envelope. Only
integer exponents are needed to bound the moments in (57) and (58).
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

/-- The integer `Lᵖ` norms of `g` grow at most linearly with slope `B`. -/
def LpGrowth {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) (B : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → MemLp g (n : ℝ≥0∞) μ ∧ (eLpNorm g (n : ℝ≥0∞) μ).toReal ≤ n * B

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {g : X → ℝ} {B : ℝ}

/-- Every nonnegative integer power of the envelope is integrable. -/
theorem LpGrowth.integrable_pow (hlp : LpGrowth μ g B) (hg : ∀ x, 0 ≤ g x) (n : ℕ) :
    Integrable (fun x => g x ^ n) μ := by
  by_cases hn : n = 0
  · simp [hn]
  simpa only [Real.norm_of_nonneg (hg _)] using
    (hlp n (Nat.pos_of_ne_zero hn)).1.integrable_norm_pow hn

/-- The factorial estimate used to pass from (57) to (58). The zeroth
moment is one, including when the envelope vanishes. -/
theorem LpGrowth.integral_pow_le (hlp : LpGrowth μ g B) (hg : ∀ x, 0 ≤ g x)
    (hB : 0 ≤ B) (n : ℕ) :
    (∫ x, g x ^ n ∂μ) ≤ (Real.exp 1 * B) ^ n * n.factorial := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨hm, hnorm⟩ := hlp n (Nat.pos_of_ne_zero hn)
  have hi : 0 ≤ ∫ x, g x ^ n ∂μ := integral_nonneg fun x => pow_nonneg (hg x) n
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hfact := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n)
  calc
    _ = (eLpNorm g (n : ℝ≥0∞) μ).toReal ^ n := by
      rw [hm.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn) (by simp),
        ENNReal.toReal_natCast]
      simp only [Real.rpow_natCast, Real.norm_of_nonneg (hg _)]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), Real.rpow_inv_natCast_pow hi hn]
    _ ≤ ((n : ℝ) * B) ^ n := pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm n
    _ = (n : ℝ) ^ n * B ^ n := mul_pow _ _ _
    _ ≤ Real.exp n * n.factorial * B ^ n := mul_le_mul_of_nonneg_right hfact (pow_nonneg hB n)
    _ = _ := by rw [mul_pow, Real.exp_one_pow, mul_right_comm]

end JabinWang
