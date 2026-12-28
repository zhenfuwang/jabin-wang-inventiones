import JabinWang.ShearInverseSquare

/-!
# Lower bounds for the regularized charge on metric balls
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {c : Cell m}

open Metric

theorem square_global (y : Cell m) :
    square y ≤ distanceFactor m * ‖y + offset m‖ ^ 2 := by
  calc
    square y ≤ ∑ _ : Fin m, 2 * (π ^ 2 * ‖y + offset m‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [component]
      have hv := Real.sin_sq_le_sq (x := π * (y + offset m) j)
      rw [mul_pow] at hv
      have hw := norm_le_pi_norm (y + offset m) j
      rw [Real.norm_eq_abs] at hw
      exact mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (hw.trans (le_abs_self _))) (sq_nonneg _))) (by norm_num)
    _ = _ := by simp [distanceFactor]; ring

theorem charge_test (m : ℕ) (hδ : 0 < δ) (s : ℝ) :
    PeriodicTest (charge (m := m) δ s) :=
  constant_test (barrier_test m hδ (s + 2)) (2 * (s + 1) * δ)

def ballFactor (m : ℕ) := (1 + distanceFactor m)^2 / 2

theorem ballFactor_nonneg (m : ℕ) : 0 ≤ ballFactor m := by unfold ballFactor; positivity

theorem charge_ball (hm : 0 < m) (hr : 0 < r) {x y : Cell m} (hy : y ∈ closedBall x r) :
    1 ≤ (ballFactor m * r^2) * charge (r^2) 0 (y + (-x - offset m)) := by
  let z := y + (-x - offset m)
  have hn : ‖z + offset m‖ ≤ r := by
    rw [show z + offset m = y - x by dsimp [z]; abel, ← dist_eq_norm]
    exact hy
  have hz : shifted (r^2) z ≤ (1 + distanceFactor m) * r^2 := by
    rw [shifted,add_mul,one_mul]
    exact add_le_add le_rfl ((square_global z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn 2) (factor_pos hm).le))
  have hpos := shifted_pos (sq_pos_of_pos hr) z
  have ht := pow_le_pow_left₀ hpos.le hz 2
  change 1 ≤ ballFactor m * r^2 * charge (r^2) 0 z
  simp only [ballFactor, charge, zero_add, mul_one, barrier, rpow_neg hpos.le, rpow_two]
  rw [← mul_assoc, ← div_eq_mul_inv, one_le_div (sq_pos_of_pos hpos)]
  exact ht.trans_eq (by ring)

end

end Shear

end JabinWang
