import JabinWang.GreenSlope
import JabinWang.GreenPotentialOrder

/-!
# Uniform bounds on the two periodic Poisson sources
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

def poleOrder (m : ℕ) : ℝ := (m:ℝ)/2 - 1

theorem pole_nonneg (hm : 1 < m) : 0 ≤ poleOrder m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold poleOrder
  linarith

/-- At the Green exponent the source is a positive approximate charge
up to an error of the order of the original potential. -/
theorem lap_charge (hm : 1 < m) (hδ : 0 < δ) (y : Cell m) :
    let s := poleOrder m
    k^2 * charge δ s y - k^2 * barrier δ s y ≤ -lap (potential δ s) y ∧
    |lap (potential δ s) y| ≤
      k^2 * charge δ s y + k^2 * (s+1) * barrier δ s y := by
  intro s
  have hs : 0 ≤ s := pole_nonneg hm
  have hz : m - 2 * (s+1) = 0 := by unfold s poleOrder; ring
  have hl := source_lower hδ hs y
  have hu := source_upper hδ hs y
  rw [hz,zero_mul,zero_add] at hl hu
  have hh : 0 ≤ charge δ s y := charge_nonneg hδ hs _
  have hb := barrier_pos hδ s y
  have he : |source δ s y| ≤ charge δ s y + (s+1) * barrier δ s y := by
    rw [abs_le]
    exact ⟨by nlinarith only [hl,hh,hs,hb],hu⟩
  rw [← abs_neg (lap _ _),potential_lap hδ,abs_mul,abs_of_nonneg (sq_nonneg _),
    ← mul_sub, mul_assoc (k^2) (s+1),← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),mul_le_mul_of_nonneg_left he (sq_nonneg _)⟩

/-- Decreasing the exponent by a quarter leaves a strictly positive
coefficient in front of a power stronger than the first derivatives
of the main test. In dimension two this uses a negative exponent. -/
theorem lap_auxiliary (hm : 1 < m) (hδ : 0 < δ) (y : Cell m) :
    let s := poleOrder m
    k^2 * ((1/2) * barrier δ (s+3/4) y - barrier δ (s-1/4) y) ≤
      -lap (potential δ (s-1/4)) y := by
  intro s
  let t := s-1/4
  have ht : 0 ≤ t + 1 := by unfold t; linarith [show 0 ≤ s from pole_nonneg hm]
  have ha : m - 2 * (t+1) = 1/2 := by unfold t s poleOrder; ring
  have hb : s + 3/4 = t + 1 := by unfold t; ring
  have hz : 0 ≤ charge δ t y := by
    have := barrier_pos hδ (t+2) y
    unfold charge
    positivity
  have hx := mul_nonneg ht (mul_nonneg (barrier_pos hδ (t+2) y).le (defect_nonneg y))
  rw [potential_lap hδ,hb]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  change (1/2) * barrier δ (t+1) y - barrier δ t y ≤ source δ t y
  rw [source,ha]
  exact sub_le_sub ((le_add_of_nonneg_right hz).trans (le_add_of_nonneg_right hx))
    (barrier_square hδ t y)

end Shear.Green

end

end JabinWang
