import JabinWang.MorreyCentered
import JabinWang.MorreyPeriod

/-!
# Large centered averages of a periodic function

A ball with radius at least four and center in the unit cell fits
inside a ball with integer radius at the origin. Counting cells
bounds its average by a dimensional multiple of the cell integral.
-/

namespace JabinWang.Morrey
open MeasureTheory Set Metric

variable {d : ℕ} {F : Cell d → ℝ} {x : Cell d} {r : ℝ}

theorem large_average
    (hp : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ)))
    (hi : Integrable F (torusVolume d)) (hx : ‖x‖ ≤ 1) (hr : 4 ≤ r) :
    centeredAverage F x r ≤ 2^d * ∫ y, |F y| ∂torusVolume d := by
  have hr' : 0 < r := by linarith
  let m := ⌈r+1⌉₊
  have hl : r+1 ≤ (m : ℝ) := Nat.le_ceil _
  have hu : (m : ℝ) < r+1+1 := Nat.ceil_lt_add_one (by positivity)
  have he : closedBall x r ⊆ closedBall (0 : Cell d) m := by
    intro y hy
    have hx' : dist x 0 ≤ 1 := mem_closedBall_zero_iff.mpr hx
    exact mem_closedBall.mpr ((dist_triangle _ x _).trans
      ((add_le_add (mem_closedBall.mp hy) hx').trans hl))
  have hp' (b : Fin d → ℤ) :
      Function.Periodic (fun y => |F y|) (fun j => (b j : ℝ)) :=
    fun y => congrArg (|·|) (hp b y)
  have ha := (periodic_locallyIntegrable hp' hi.abs).integrableOn_isCompact
    (isCompact_closedBall (0 : Cell d) m)
  rw [centeredAverage, centered_volume x hr'.le, div_le_iff₀ (by positivity)]
  refine (setIntegral_mono_set ha (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ hy => he hy)).trans ((periodic_ball_cost m hp' hi.abs
    (fun _ => abs_nonneg _)).trans ?_)
  rw [mul_right_comm ((2 : ℝ)^d), ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (integral_nonneg fun _ => abs_nonneg _)

theorem centered_average_witness {A : ℝ} (ha : 0 < A)
    (hx : ENNReal.ofReal A < centeredMaximal F x) :
    ∃ r : ℝ, 0 < r ∧ A * (2*r)^d < ∫ y in closedBall x r, |F y| := by
  obtain ⟨r,h⟩ := lt_iSup_iff.mp hx
  obtain ⟨hr,h⟩ := lt_iSup_iff.mp h
  refine ⟨r,hr,?_⟩
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le, centeredAverage,
    centered_volume x hr.le, lt_div_iff₀ (by positivity)] at h
  exact h

end JabinWang.Morrey
