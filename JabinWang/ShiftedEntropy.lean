import JabinWang.ExistenceCost
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Entropy and pressure relative to a positive background
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

/-- The derivative of the entropy at density p above background R. -/
def shiftLog (R p : ℝ) := log (R + p) - log R

def shiftEntropy (R p : ℝ) := (R + p) * shiftLog R p - p

/-- The pressure associated with the shifted entropy. Its derivative
is p divided by R + p. -/
def shiftPressure (R p : ℝ) := p - R * shiftLog R p

theorem shift_dual (R p : ℝ) :
    p * shiftLog R p = shiftEntropy R p + shiftPressure R p := by
  unfold shiftEntropy shiftPressure
  ring

theorem shiftLog_eq (hR : 0 < R) (hp : 0 ≤ p) :
    shiftLog R p = log (1 + p/R) := by
  rw [shiftLog,← Real.log_div (by positivity) hR.ne',add_div,div_self hR.ne']

theorem shiftLog_nonneg (hR : 0 < R) (hp : 0 ≤ p) : 0 ≤ shiftLog R p :=
  sub_nonneg.mpr (log_le_log hR (le_add_of_nonneg_right hp))

theorem shiftLog_lower (hR : 0 < R) (hp : 0 ≤ p) :
    p / (R + p) ≤ shiftLog R p := by
  rw [shiftLog,← Real.log_div (by positivity) hR.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  exact le_of_eq (by field_simp; ring)

theorem shiftLog_upper (hR : 0 < R) (hp : 0 ≤ p) : shiftLog R p ≤ p / R := by
  rw [shiftLog_eq hR hp]
  exact (log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left _ _)

theorem shiftPressure_nonneg (hR : 0 < R) (hp : 0 ≤ p) : 0 ≤ shiftPressure R p := by
  rw [shiftPressure,sub_nonneg,mul_comm,← le_div_iff₀ hR]
  exact shiftLog_upper hR hp

theorem shiftPressure_upper (hR : 0 < R) (hp : 0 ≤ p) :
    shiftPressure R p ≤ p ^ 2 / (R + p) := by
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (shiftLog_lower hR hp) hR.le) p).trans_eq ?_
  field_simp
  ring

theorem shiftEntropy_nonneg (hR : 0 < R) (hp : 0 ≤ p) : 0 ≤ shiftEntropy R p := by
  have hh : 0 < R + p := by positivity
  rw [shiftEntropy,sub_nonneg,mul_comm,← div_le_iff₀ hh]
  exact shiftLog_lower hR hp

/-- A tangent inequality that remains valid for a vacuum value q. -/
theorem shiftEntropy_support (hR : 0 < R) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    shiftEntropy R p + (q - p) * shiftLog R p ≤ shiftEntropy R q := by
  have hr : 0 < R + q := by positivity
  have hu := log_le_sub_one_of_pos (div_pos (by positivity : 0 < R + p) hr)
  rw [log_div (by positivity) hr.ne',le_sub_iff_add_le,le_div_iff₀ hr] at hu
  unfold shiftEntropy shiftLog
  linarith only [hu]

theorem shiftEntropy_lower (hR : 0 < R) (hp : 0 ≤ p) :
    p ^ 2 / (R + p) ≤ 4 * shiftEntropy R p := by
  have hq : 0 ≤ p/2 := by positivity
  have hl := (div_le_div_of_nonneg_left hq (by positivity : 0 < R + p/2)
    (by linarith : R + p/2 ≤ R + p)).trans (shiftLog_lower hR hq)
  have ht := shiftEntropy_support hR hq hp
  have h : p ^ 2 / (R + p) = 4 * (p/2 * (p/2 / (R + p))) := by ring
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left hl hq,ht,shiftEntropy_nonneg hR hq]

end

end Existence

end JabinWang
