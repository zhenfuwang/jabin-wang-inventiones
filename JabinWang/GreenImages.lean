import JabinWang.GreenPole
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Summable geometric control of the vertical translates
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open scoped Topology Real

noncomputable section

variable {z : ℂ}

/-- Vertical translates in the upper half-plane. -/
def up (n : ℕ) (z : ℂ) := z + ((n : ℂ) + 1) * I

/-- Subtract the limiting value of the cotangent before summing. -/
def imageTerm (n : ℕ) (z : ℂ) := line (up n z) + π * I

private def nome (z : ℂ) := exp (2 * π * I * z)

private def ratio := Real.exp (-2 * π)

private def first := Real.exp (-π / 2)

private theorem ratio_pos : 0 < ratio := Real.exp_pos _

private theorem ratio_lt : ratio < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])

private theorem first_lt : first < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])

private theorem norm_nome (n : ℕ) (hz : -(3/4) ≤ z.im) :
    ‖nome (up n z)‖ ≤ first * ratio ^ n := by
  unfold nome first ratio
  rw [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  simp [up, mul_re, mul_im]
  nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]

private theorem image_eq {w : ℂ} (h : ‖nome w‖ < 1) :
    line w + π * I = (π : ℂ) * 2 * nome w / (I * (1 - nome w)) := by
  have he : 1 - nome w ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at h; exact lt_irrefl _ h)
  have hn := mul_ne_zero I_ne_zero he
  rw [line, Complex.cot_pi_eq_exp_ratio]
  change (π : ℂ) * ((nome w + 1) / (I * (1 - nome w))) + π * I = _
  apply (eq_div_iff hn).mpr
  rw [add_mul, mul_assoc (π : ℂ) (_ / _), div_mul_cancel₀ _ hn,
    mul_assoc (π : ℂ) I, ← mul_assoc I, I_mul_I]
  ring

private def majorant (n : ℕ) := (π * 2 / (1 - first)) * ratio ^ n

private theorem summable_majorant : Summable majorant :=
  (summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left _

private theorem image_bound (n : ℕ) (hz : -(3/4) ≤ z.im) :
    ‖imageTerm n z‖ ≤ majorant n := by
  have hq := norm_nome n hz
  have hq₁ : ‖nome (up n z)‖ ≤ first :=
    hq.trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ ratio_pos.le ratio_lt.le))
  have hq₂ : ‖nome (up n z)‖ ≤ ratio ^ n :=
    hq.trans (mul_le_of_le_one_left (pow_nonneg ratio_pos.le _) first_lt.le)
  have hd : 1 - first ≤ ‖1 - nome (up n z)‖ := by
    simpa using (sub_le_sub_left hq₁ ‖(1 : ℂ)‖).trans (norm_sub_norm_le _ _)
  rw [imageTerm, image_eq (hq₁.trans_lt first_lt), norm_div, norm_mul, norm_mul,
    norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat, majorant, div_mul_eq_mul_div]
  have hr := ratio_pos
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq₂ (by positivity))
    (sub_pos.mpr first_lt) hd

theorem image_summable (hz : -(3/4) ≤ z.im) : Summable fun n => imageTerm n z :=
  .of_norm_bounded summable_majorant (fun i => image_bound i hz)

def tail (z : ℂ) := ∑' n : ℕ, imageTerm n z

theorem analyticAt_tail (hz : -(3/4) < z.im) : AnalyticAt ℂ tail z := by
  have hU : IsOpen {w : ℂ | -(3/4) < w.im} := isOpen_lt continuous_const continuous_im
  have hd : ∀ n, DifferentiableOn ℂ (imageTerm n) {w | -(3/4) < w.im} := by
    intro n w hw
    have hp : 0 < (up n w).im := by
      change -(3 / 4) < w.im at hw
      simp [up]
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
    have hs : sin (π * up n w) ≠ 0 := by
      intro h
      obtain ⟨k, he⟩ := sine_zero h
      simp [he] at hp
    exact (((differentiableAt_line hs).comp w
      (show DifferentiableAt ℂ (up n) w by unfold up; fun_prop)).add_const _).differentiableWithinAt
  exact (Complex.differentiableOn_tsum_of_summable_norm summable_majorant hd hU
    (fun n w hw => image_bound n (le_of_lt hw))).analyticAt (hU.mem_nhds hz)

end

end SquareGreen

end JabinWang
