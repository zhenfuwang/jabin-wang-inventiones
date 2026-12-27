import JabinWang.InviscidClosedRates
import JabinWang.EntropyRate

/-!
# The equal-diffusion rate retains the finite entropy shift
-/

namespace JabinWang
open Set
open scoped ENNReal

variable {d N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
    {U A T : ℝ}

/-- For product initial data the dependence on the particle number is
exactly inverse-linear, with no diffusion parameter in the bound. -/
theorem Inviscid.ClosedEqual.product_rate (h : Inviscid.ClosedEqual ρ r U A T)
    (hN : 0 < N) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) = 0) :
    intervalKL ρ r T ≤ ENNReal.ofReal ((Real.exp (U * A * T) - 1) / N) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfin : (1 : ℝ≥0∞) / N ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hN.ne')
  refine iSup₂_le fun t ht => ?_
  apply ENNReal.le_of_add_le_add_right hfin
  refine (h t ht).trans ?_
  dsimp only
  rw [h0, zero_add, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_div_of_pos hn, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← add_div, sub_add_cancel, mul_one_div]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hU hA))) hn.le

end JabinWang
