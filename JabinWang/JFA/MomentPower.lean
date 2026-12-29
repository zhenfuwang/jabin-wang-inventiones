import JabinWang.JFA.CappedPower
import JabinWang.JFA.KineticLaw

/-!
# Phase moments

Comparison of the moment in Proposition 1 with a smooth positive power
of the phase radius. All estimates hold also for fractional orders.
-/

namespace JabinWang.JFA
open MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V]
  {k M : ℝ}

def phaseRadius (z : Phase V) := 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

def phasePower (k : ℝ) (z : Phase V) := phaseRadius z ^ k

/-- The order 2k moment integrand in (1.5). -/
def phaseMoment (k : ℝ) (z : Phase V) := 1 + ‖z.1‖ ^ (2*k) + ‖z.2‖ ^ (2*k)

theorem phaseRadius_one (z : Phase V) : 1 ≤ phaseRadius z := by unfold phaseRadius; simp [add_assoc]; positivity

theorem phaseRadius_pos (z : Phase V) : 0 < phaseRadius z := zero_lt_one.trans_le (phaseRadius_one z)

theorem phaseRadius_smooth [InnerProductSpace ℝ V] : ContDiff ℝ ∞ (phaseRadius (V := V)) :=
  (contDiff_const.add (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ)

theorem phasePower_smooth [InnerProductSpace ℝ V] (k : ℝ) : ContDiff ℝ ∞ (phasePower (V := V) k) :=
  phaseRadius_smooth.rpow contDiff_const fun z => (phaseRadius_pos z).ne'

theorem phasePower_pos (k : ℝ) (z : Phase V) : 0 < phasePower k z :=
  Real.rpow_pos_of_pos (phaseRadius_pos _) _

theorem phaseMoment_pos (k : ℝ) (z : Phase V) : 0 < phaseMoment k z := by
  unfold phaseMoment
  positivity

theorem phaseMoment_continuous (hk : 0 ≤ k) : Continuous (phaseMoment (V := V) k) :=
  (continuous_const.add (continuous_fst.norm.rpow_const fun _ => Or.inr
    (mul_nonneg (by norm_num) hk))).add (continuous_snd.norm.rpow_const fun _ =>
    Or.inr (mul_nonneg (by norm_num) hk))

theorem moment_eq (k : ℝ) (z : Phase V) :
    phaseMoment k z = 1 + (‖z.1‖^2)^k + (‖z.2‖^2)^k := by
  have he (x : V) : ‖x‖ ^ (2*k) = (‖x‖ ^ 2)^k := by
    simpa using Real.rpow_natCast_mul (norm_nonneg x) 2 k
  rw [phaseMoment,he,he]

theorem moment_le_power (hk : 0 ≤ k) (z : Phase V) :
    phaseMoment k z ≤ 3 * phasePower k z := by
  rw [moment_eq,phasePower]
  have hx : ‖z.1‖^2 ≤ phaseRadius z := by unfold phaseRadius; linarith [sq_nonneg ‖z.2‖]
  have hv : ‖z.2‖^2 ≤ phaseRadius z := by unfold phaseRadius; linarith [sq_nonneg ‖z.1‖]
  linarith [Real.one_le_rpow (phaseRadius_one z) hk,Real.rpow_le_rpow (sq_nonneg _) hx hk,
    Real.rpow_le_rpow (sq_nonneg _) hv hk]

theorem power_le_moment (hk : 0 ≤ k) (z : Phase V) :
    phasePower k z ≤ (3:ℝ)^k * phaseMoment k z := by
  let A := max 1 (max (‖z.1‖ ^ 2) (‖z.2‖ ^ 2))
  have ha : 1 ≤ A := le_max_left _ _
  have hr : phaseRadius z ≤ 3*A := by
    have hx : ‖z.1‖^2 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hv : ‖z.2‖^2 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    unfold phaseRadius
    linarith
  refine (Real.rpow_le_rpow (phaseRadius_pos _).le hr hk).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans ha),moment_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx := Real.rpow_nonneg (sq_nonneg ‖z.1‖) k
  have hv := Real.rpow_nonneg (sq_nonneg ‖z.2‖) k
  unfold A
  rcases max_choice (1:ℝ) (max (‖z.1‖ ^ 2) (‖z.2‖ ^ 2)) with h|h
  · rw [h,Real.one_rpow]; linarith
  rw [h]
  rcases max_choice (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) with he|he <;> rw [he] <;> linarith

theorem speed_radius (z : Phase V) : ‖z.2‖ ≤ phaseRadius z := by
  unfold phaseRadius
  nlinarith [sq_nonneg ‖z.1‖,sq_nonneg (‖z.2‖-1)]

theorem transport_radius [InnerProductSpace ℝ V] (z : Phase V) {b : V} (hb : ‖b‖ ≤ M) :
    |⟪z.1,z.2⟫ + ⟪z.2,b⟫| ≤ phaseRadius z * (1+M) := by
  refine (abs_add_le _ _).trans ?_
  rw [mul_add,mul_one]
  refine add_le_add ((abs_real_inner_le_norm _ _).trans ?_)
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (speed_radius z) hb (norm_nonneg _) (phaseRadius_pos z).le))
  unfold phaseRadius
  nlinarith [sq_nonneg (‖z.1‖-‖z.2‖)]

theorem score_moment (k : ℝ) (z : Phase V) :
    (1 + ‖z.1‖ ^ k + ‖z.2‖ ^ k)^2 ≤ 3 * phaseMoment k z := by
  have he (x : V) : ‖x‖ ^ (2*k) = (‖x‖ ^ k)^2 := by
    rw [mul_comm]
    simpa using Real.rpow_mul_natCast (norm_nonneg x) k 2
  rw [phaseMoment,he,he]
  nlinarith [sq_nonneg (1 - ‖z.1‖ ^ k),sq_nonneg (1 - ‖z.2‖ ^ k),
    sq_nonneg (‖z.1‖ ^ k - ‖z.2‖ ^ k)]

end
end JabinWang.JFA
