import JabinWang.GreenChargeComparison

/-!
# A lower bound on the mass of a regularized charge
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

/-- A fixed fraction of the total scale is already present on the cube
of side r around the pole when the parameter is r². -/
def floorMass (m : ℕ) := m * (1 + distanceFactor m) ^ (-(poleOrder m + 2))

theorem floorMass_pos (hm : 1 < m) : 0 < floorMass m := by
  have h := factor_pos (show 0 < m by omega)
  unfold floorMass
  positivity

theorem charge_scaling (hm : 1 < m) (hr : 0 < r) :
    r ^ m * (m * r^2 * ((1 + distanceFactor m) * r^2) ^ (-(poleOrder m + 2))) =
      floorMass m := by
  have hh := factor_pos (show 0 < m by omega)
  have he : (r^2) ^ (-(poleOrder m + 2)) = (r^m * r^2)⁻¹ := by
    rw [← Real.rpow_two,← Real.rpow_mul hr.le,
      show 2 * -(poleOrder m + 2) = -((m:ℝ) + 2) by unfold poleOrder; ring,
      Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_natCast]
  rw [mul_rpow (by positivity) (by positivity),he,floorMass]
  field_simp

theorem charge_on_ball (hm : 1 < m) (hr : 0 < r) {y : Cell m}
    (hy : y ∈ closedBall (-offset m) (r/2)) :
    floorMass m ≤ r^m * charge (r^2) (poleOrder m) y := by
  have hx : ‖y + offset m‖ ≤ r := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hy
    exact hy.trans (half_le_self hr.le)
  have hh := factor_pos (show 0 < m by omega)
  have he : shifted (r^2) y ≤ (1 + distanceFactor m) * r^2 := by
    rw [shifted,add_mul,one_mul]
    exact add_le_add le_rfl ((square_global y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hh.le))
  rw [← charge_scaling hm hr,charge,show 2 * (poleOrder m + 1) = (m:ℝ) by
    unfold poleOrder; ring]
  have hs := pole_nonneg hm
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (shifted_pos (sq_pos_of_pos hr) _) he (by linarith))
      (by positivity)) (by positivity)

theorem inner_volume (m : ℕ) (hr : 0 < r) (hr' : r < 1) :
    (torusVolume m).real (closedBall (-offset m) (r/2)) = r^m := by
  have he : closedBall (-offset m) (r/2) ⊆ testCell m := by
    intro y hy j _
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hy
    have hx := (norm_le_pi_norm (y + offset m) j).trans hy
    rw [Pi.add_apply,offset,Real.norm_eq_abs,abs_le] at hx
    exact ⟨by linarith only [hx.1,hr'],by linarith only [hx.2,hr']⟩
  rw [Measure.real,torusVolume,Measure.restrict_apply measurableSet_closedBall,
    inter_eq_left.mpr he,Real.volume_pi_closedBall _ (by positivity),Fintype.card_fin,
    mul_div_cancel₀ _ two_ne_zero,ENNReal.toReal_ofReal (by positivity)]

end Shear.Green

end

end JabinWang
