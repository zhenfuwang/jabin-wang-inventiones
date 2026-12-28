import JabinWang.EnergyTest

/-!
# Absorbing the levels with rapidly decreasing measure
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q r a b A B C : ℝ}

theorem exponent (hp : Real.HolderConjugate r p)
    (hq : Real.HolderConjugate (d:ℝ) q) (hr : (d:ℝ)/2 ≤ r) :
    q⁻¹ * (↑(2:ℕ):ℝ) ≤ 1 + p⁻¹ := by
  have hinv := one_div_le_one_div_of_le (half_pos hq.pos) hr
  rw [one_div,one_div,inv_div,div_eq_mul_inv] at hinv
  push_cast
  linarith [hp.inv_add_inv_eq_one,hq.inv_add_inv_eq_one]

/-- Either the next level has small mass, or the previous mass in
the quadratic support estimate can be absorbed. -/
theorem absorb (hp : Real.HolderConjugate r p)
    (hq : Real.HolderConjugate (d:ℝ) q) {u v K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : (d:ℝ)/2 ≤ r) (hv' : v ≤ 1) (hK : 0 ≤ K) (hb : (a * v ^ q⁻¹) ^ 2 ≤ u * K) :
    (2 * a) ^ 2 * v ^ p⁻¹ ≤ a ^ 2 * u ^ p⁻¹ / 2 + 4 * 8 ^ p * K := by
  have hp' := hp.symm.pos
  rcases le_total ((8:ℝ) ^ p * v) u with h|h
  · have hx := rpow_le_rpow (by positivity) h (inv_nonneg.mpr hp'.le)
    rw [mul_rpow (by positivity) hv,← rpow_mul (by norm_num : (0:ℝ) ≤ 8),
      mul_inv_cancel₀ hp'.ne',rpow_one] at hx
    exact le_add_of_le_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg a)])
      (by positivity)
  rcases hv.eq_or_lt with h0|h0
  · rw [← h0,zero_rpow (inv_pos.mpr hp').ne',mul_zero]
    positivity
  have hw := rpow_le_rpow_of_exponent_ge h0 hv' (exponent hp hq hr)
  rw [rpow_add h0,rpow_one,rpow_mul_natCast hv] at hw
  rw [mul_pow] at hb
  have hx : a ^ 2 * v ^ p⁻¹ ≤ 8 ^ p * K := by
    apply le_of_mul_le_mul_left _ h0
    calc
      v * (a ^ 2 * v ^ p⁻¹) = a ^ 2 * (v * v ^ p⁻¹) := by ring
      _ ≤ u * K := (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans hb
      _ ≤ 8 ^ p * v * K := mul_le_mul_of_nonneg_right h hK
      _ = v * (8 ^ p * K) := by ring
  exact le_add_of_nonneg_of_le (by positivity) (by nlinarith)

end EnergyTest

end

end JabinWang
