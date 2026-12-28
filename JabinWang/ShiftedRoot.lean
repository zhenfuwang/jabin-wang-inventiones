import JabinWang.ShiftedEntropy
import JabinWang.FormDensity

/-!
# Testing an external field with the shifted square root
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

open EnergyTest

variable {N d : ℕ} {k φ : Cell d → ℝ}

/-- A smooth substitute for the square root. It vanishes at the
vacuum and its squared derivative costs at most 1 / (R + p). -/
def shiftedRoot (R p : ℝ) := p / √(R + p)

theorem shiftedRoot_sq (hR : 0 < R) (hp : 0 ≤ p) :
    shiftedRoot R p ^ 2 = p ^ 2 / (R + p) := by
  rw [shiftedRoot,div_pow,Real.sq_sqrt (by positivity)]

theorem shiftedRoot_majorant (hR : 0 < R) (hp : 0 ≤ p) :
    p ≤ R + shiftedRoot R p ^ 2 := by
  rw [shiftedRoot_sq hR hp,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < R + p)]
  nlinarith [sq_nonneg R]

theorem shiftedRoot_deriv (hR : 0 < R) (hp : 0 ≤ p) :
    HasDerivAt (shiftedRoot R) ((1 - p/(2*(R+p))) / √(R+p)) p := by
  have hh : 0 < R + p := by positivity
  have hs := Real.sqrt_pos.mpr hh
  have h := (hasDerivAt_id' p).div
    (((hasDerivAt_id' p).const_add R).sqrt hh.ne') hs.ne'
  convert h using 1
  dsimp only
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

theorem shiftedRoot_partial (hR : 0 < R) (h : PeriodicTest φ)
    (hp : ∀ x, 0 ≤ φ x) (j : Fin d) (x : Cell d) :
    cellPartial j (fun y => shiftedRoot R (φ y)) x ^ 2 ≤ cellPartial j φ x ^ 2 / (R + φ x) := by
  have he := (shiftedRoot_deriv hR (hp x)).comp_hasFDerivAt x
    (h.1.differentiable (by simp) x).hasFDerivAt
  have hh : 0 < R + φ x := add_pos_of_pos_of_nonneg hR (hp x)
  have ht : cellPartial j (fun y => shiftedRoot R (φ y)) x =
      ((1 - φ x/(2*(R+φ x))) / √(R+φ x)) * cellPartial j φ x := by
    unfold cellPartial
    rw [show fderiv ℝ (fun y => shiftedRoot R (φ y)) x = _ from he.fderiv]
    rfl
  have ha : φ x/(2*(R+φ x)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*(R+φ x))]
    linarith only [hp x,hR]
  have hb : 0 ≤ φ x/(2*(R+φ x)) := div_nonneg (hp x) (by positivity)
  have hc : (1 - φ x/(2*(R+φ x))) ^ 2 ≤ 1 := by
    nlinarith only [ha,hb]
  rw [ht,mul_pow,div_pow,sq_sqrt hh.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hc) hh.le

end

end Existence

end JabinWang
