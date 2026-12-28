import JabinWang.ShiftedMixture

/-!
# Differential identities for the shifted pressure and slope
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

namespace ShiftMix

variable (M : ShiftMix)

theorem shiftLog_deriv (hR : 0 < R) (hp : 0 ≤ p) :
    HasDerivAt (shiftLog R) (1 / (R+p)) p :=
  (((hasDerivAt_id' p).const_add R).log (by dsimp; positivity)).sub_const _

theorem slope_deriv (hp : 0 ≤ p) : HasDerivAt M.slope (M.curvature p) p := by
  unfold slope curvature
  exact HasDerivAt.fun_sum fun i _ => (shiftLog_deriv (M.positive i) hp).const_mul _

theorem pressure_deriv (hp : 0 ≤ p) :
    HasDerivAt M.pressure (p * M.curvature p) p := by
  unfold pressure curvature
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := ((hasDerivAt_id' p).sub
    ((shiftLog_deriv (M.positive i) hp).const_mul (M.R i))).const_mul (M.c i)
  have hr := M.positive i
  have he : M.c i * (1 - M.R i * (1 / (M.R i + p))) =
      p * (M.c i * (1 / (M.R i + p))) := by field_simp; ring
  rw [he] at h
  exact h

theorem cost_deriv (hp : 0 ≤ p) : HasDerivAt M.cost (M.slope p) p := by
  have h := ((hasDerivAt_id' p).mul (M.slope_deriv hp)).sub (M.pressure_deriv hp)
  rw [show M.cost = (fun x => x) * M.slope - M.pressure by
    funext x
    simp only [Pi.sub_apply,Pi.mul_apply,M.dual,add_sub_cancel_right]]
  simpa only [add_sub_cancel_right,one_mul] using h

theorem slope_smooth (hp : 0 ≤ p) : ContDiffAt ℝ ∞ M.slope p := by
  unfold slope shiftLog
  refine ContDiffAt.sum fun i _ => contDiffAt_const.mul
    (((contDiffAt_const.add contDiffAt_id).log ?_).sub contDiffAt_const)
  exact (add_pos_of_pos_of_nonneg (M.positive i) hp).ne'

theorem pressure_smooth (hp : 0 ≤ p) : ContDiffAt ℝ ∞ M.pressure p := by
  unfold pressure shiftPressure shiftLog
  refine ContDiffAt.sum fun i _ => contDiffAt_const.mul (contDiffAt_id.sub
    (contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).log ?_).sub contDiffAt_const)))
  exact (add_pos_of_pos_of_nonneg (M.positive i) hp).ne'

theorem curvature_continuous (hp : 0 ≤ p) : ContinuousAt M.curvature p := by
  suffices he : ContDiffAt ℝ ∞ M.curvature p from he.continuousAt
  unfold curvature
  refine ContDiffAt.sum fun i _ =>
    contDiffAt_const.mul (contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) ?_)
  exact (add_pos_of_pos_of_nonneg (M.positive i) hp).ne'

end ShiftMix

end

end Existence

end JabinWang
