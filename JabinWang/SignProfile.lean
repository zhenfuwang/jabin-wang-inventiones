import JabinWang.EvenExponential
import JabinWang.GaussianMoment

/-!
# Gaussian bounds for the symmetric sign interaction
-/

namespace JabinWang
open MeasureTheory Filter Real
open scoped Topology

variable {b x : ℝ} {N : ℕ}

noncomputable def signProfile (b : ℝ) (N : ℕ) (t : ℝ) :=
  exp (-t ^ 2) * cosh (t * (2 * √(b / N))) ^ N

theorem signProfile_nonneg (b t : ℝ) (N : ℕ) : 0 ≤ signProfile b N t :=
  mul_nonneg (exp_pos _).le (pow_nonneg (cosh_pos _).le _)

theorem one_add_half_sq_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ cosh y := by
  have h := y.hasSum_cosh.summable.sum_le_tsum (Finset.range 2)
    (fun n _ => div_nonneg ((even_two_mul n).pow_nonneg _) (Nat.cast_nonneg _))
  rw [cosh_eq_tsum]
  convert h using 1
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem signProfile_upper (hb : 0 ≤ b) (hN : 0 < N) (t : ℝ) :
    signProfile b N t ≤ exp (-(1 - 2 * b) * t ^ 2) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold signProfile
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cosh_pos _).le
    (cosh_le_exp_half_sq _) _) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem log_one_add_lower_sq (hx : 0 ≤ x) : x - x ^ 2 ≤ log (1 + x) := by
  have hp : 0 < 1 + x := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  refine le_trans ?_ (by linarith : 1 - (1 + x)⁻¹ ≤ log (1 + x))
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
  nlinarith [pow_nonneg hx 3]

theorem signProfile_lower (hb : 0 ≤ b) (hN : 0 < N) (t : ℝ) :
    exp (-(1 - 2 * b) * t ^ 2 - (2 * b * t ^ 2) ^ 2 / N) ≤ signProfile b N t := by
  let x := 2 * b * t ^ 2 / (N : ℝ)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx : 0 ≤ x := by unfold x; positivity
  have he : 1 + x ≤ cosh (t * (2 * √(b / N))) := by
    refine le_trans (le_of_eq ?_) (one_add_half_sq_le_cosh _)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    unfold x
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he N)
    (exp_pos (-t ^ 2)).le)
  rw [← Real.exp_log (by positivity : 0 < 1 + x),← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (log_one_add_lower_sq hx) hn.le) _)
  apply le_of_eq
  unfold x
  field_simp
  ring

theorem signProfile_tendsto (hb : 0 ≤ b) (t : ℝ) :
    Tendsto (fun N => signProfile b N t) atTop (𝓝 (exp (-(1 - 2 * b) * t ^ 2))) := by
  have ht : Tendsto (fun N : ℕ => (2 * b * t ^ 2) ^ 2 / N) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul ((2 * b * t ^ 2) ^ 2)
  have hl := (Real.continuous_exp.tendsto _).comp (ht.const_sub (-(1 - 2 * b) * t ^ 2))
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN using signProfile_lower hb hN t
  · filter_upwards [eventually_gt_atTop 0] with N hN using signProfile_upper hb hN t

end JabinWang
