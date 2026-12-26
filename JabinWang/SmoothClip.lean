import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded smooth approximations of the identity

The rational functions below have derivative of absolute value at most
one. Both the functions and their derivatives converge pointwise, so the
same truncation can be used on both sides of a weak derivative identity.
-/

namespace JabinWang
open Filter
open scoped Topology ContDiff

noncomputable def smoothClip (n : ℕ) (x : ℝ) : ℝ :=
  x / (1 + ((n : ℝ) + 1)⁻¹ * x ^ 2)

noncomputable def clipSlope (n : ℕ) (x : ℝ) : ℝ :=
  (1 - ((n : ℝ) + 1)⁻¹ * x ^ 2) / (1 + ((n : ℝ) + 1)⁻¹ * x ^ 2) ^ 2

private theorem clip_pos (n : ℕ) (x : ℝ) : 0 < 1 + ((n : ℝ) + 1)⁻¹ * x ^ 2 := by
  positivity

theorem smoothClip_smooth (n : ℕ) : ContDiff ℝ ∞ (smoothClip n) :=
  contDiff_id.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    (fun x => (clip_pos n x).ne')

theorem clipSlope_continuous (n : ℕ) : Continuous (clipSlope n) :=
  (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).div
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)
    (fun x => pow_ne_zero _ (clip_pos n x).ne')

theorem smoothClip_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (smoothClip n) (clipSlope n x) x := by
  have h := hasDerivAt_id' x
  convert h.div (((h.fun_pow 2).const_mul ((n : ℝ) + 1)⁻¹).const_add 1)
    (clip_pos n x).ne' using 1
  unfold clipSlope
  ring

theorem smoothClip_le (n : ℕ) (x : ℝ) : |smoothClip n x| ≤ |x| := by
  rw [smoothClip, abs_div, abs_of_pos (clip_pos n x)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem smoothClip_bound (n : ℕ) (x : ℝ) : |smoothClip n x| ≤ (n : ℝ) + 1 := by
  rw [smoothClip, abs_div, abs_of_pos (clip_pos n x), div_le_iff₀ (clip_pos n x),
    mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1), Nat.cast_nonneg (α := ℝ) n]

theorem clipSlope_bound (n : ℕ) (x : ℝ) : |clipSlope n x| ≤ 1 := by
  let b := ((n : ℝ) + 1)⁻¹ * x ^ 2
  have hb : 0 ≤ b := by unfold b; positivity
  change |(1 - b) / (1 + b) ^ 2| ≤ 1
  rw [abs_div, abs_of_nonneg (sq_nonneg (1 + b)), div_le_iff₀ (by positivity), one_mul, abs_le]
  constructor <;> nlinarith

private theorem clip_scale (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * x ^ 2) atTop (𝓝 0) := by
  simpa only [one_div, zero_mul] using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (x ^ 2)

theorem tendsto_smoothClip (x : ℝ) :
    Tendsto (fun n => smoothClip n x) atTop (𝓝 x) := by
  simpa only [smoothClip, add_zero, div_one] using
    (tendsto_const_nhds (x := x)).div ((clip_scale x).const_add 1) (by norm_num)

theorem tendsto_clipSlope (x : ℝ) :
    Tendsto (fun n => clipSlope n x) atTop (𝓝 1) := by
  simpa only [clipSlope, sub_zero, add_zero, one_pow, div_one] using
    ((clip_scale x).const_sub 1).div (((clip_scale x).const_add 1).pow 2) (by norm_num)

end JabinWang
