import JabinWang.GreenComparison
import JabinWang.ShearBallDensity

/-!
# The negative Green exponent on the circle
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {ν₁ ξ : Measure (Cell 1)}

theorem line_ball (hr : 0 < r) {x y : Cell 1} (hy : y ∈ closedBall x r) :
    (1 + distanceFactor 1) ^ ((-3:ℝ)/2) ≤
      r * charge (r^2) (-1/2) (y + (-x - offset 1)) := by
  let z := y + (-x - offset 1)
  have hn : ‖z + offset 1‖ ≤ r := by
    rw [show z + offset 1 = y - x by dsimp [z]; abel, ← dist_eq_norm]
    exact hy
  have hf := factor_pos (by decide : 0 < 1)
  have hz : shifted (r^2) z ≤ (1 + distanceFactor 1) * r^2 := by
    rw [shifted,add_mul,one_mul]
    exact add_le_add le_rfl ((square_global z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn 2) hf.le))
  have he : (r^2) ^ ((-3:ℝ)/2) = (r^3)⁻¹ := by
    rw [← Real.rpow_two,← rpow_mul hr.le,show (2:ℝ) * (-3/2) = -↑(3:ℕ) by norm_num,
      rpow_neg hr.le,rpow_natCast]
  rw [charge,barrier,show (2:ℝ)*(-1/2+1) = 1 by norm_num,one_mul,
    show (-(-1/2+2):ℝ) = -3/2 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (shifted_pos (sq_pos_of_pos hr) z) hz (by norm_num))
      (sq_nonneg _)) hr.le)
  rw [mul_rpow (by positivity) (by positivity),he]
  exact le_of_eq (by field_simp)

/-- At exponent -1/2 both the primitive and its slope are bounded
independently of the scale. -/
theorem line_test (hσ : 0 < σ) (hB : 0 ≤ B) (hδ : δ ∈ Ioc (0:ℝ) 1) (y : Cell 1) :
    potential δ (-1/2) y ≤ 2 * √3 ∧
    intensity σ * charge δ (-1/2) y ≤ lower σ B (potential δ (-1/2)) y +
      (intensity σ * √3 + B * √(2*k^2)) := by
  have hb : barrier δ (-1/2) y = √(shifted δ y) := by
    rw [barrier,Real.sqrt_eq_rpow,show (-(-1/2):ℝ) = 1/2 by norm_num]
  have hc : ceiling 1 = 3 := by norm_num [ceiling]
  have hd := slope_bound hδ.1 (-1/2) y
  rw [show (-1/2+1/2:ℝ) = 0 by norm_num,barrier,neg_zero,rpow_zero,
    Nat.cast_one,one_mul,mul_one] at hd
  constructor
  · rw [potential_eq (by norm_num),hc,hb,show (-(-1/2):ℝ) = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow]
    linarith [Real.sqrt_nonneg (shifted δ y)]
  have hx : charge δ (-1/2) y - √3 ≤ source δ (-1/2) y := by
    have hl := (barrier_square hδ.1 (-1/2) y).trans (hb.trans_le
      (Real.sqrt_le_sqrt ((shifted_le hδ y).trans_eq hc)))
    have hh := mul_nonneg (barrier_pos hδ.1 (-1/2+2) y).le (defect_nonneg y)
    unfold source
    rw [Nat.cast_one]
    linarith only [hl,hh]
  rw [lower,potential_lap hδ.1,← mul_assoc σ]
  change _ ≤ intensity σ * _ - _ + _
  linarith only [mul_le_mul_of_nonneg_left hx (intensity_pos hσ).le,
    mul_le_mul_of_nonneg_left hd hB]

end Shear.Green

end

end JabinWang
