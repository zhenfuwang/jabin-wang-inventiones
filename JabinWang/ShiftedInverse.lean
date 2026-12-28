import JabinWang.ShiftedDifferential

/-!
# Solving the mixed entropy test in logarithmic coordinates
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

namespace ShiftMix

variable (M : ShiftMix)

/-- The logarithm of the trial density is a free real variable. -/
def transform (a b y : ℝ) := a * y + b * M.slope (exp y)

def inverse (a b : ℝ) := Function.invFun (M.transform a b)

theorem transform_smooth (a b : ℝ) : ContDiff ℝ ∞ (M.transform a b) := by
  refine contDiff_iff_contDiffAt.mpr fun x =>
    (contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul ?_)
  exact (M.slope_smooth (exp_pos x).le).comp x Real.contDiff_exp.contDiffAt

theorem transform_deriv (a b y : ℝ) :
    HasDerivAt (M.transform a b) (a + b * (M.curvature (exp y) * exp y)) y := by
  have h := ((hasDerivAt_id' y).const_mul a).add
    (((M.slope_deriv (exp_pos y).le).comp y (Real.hasDerivAt_exp y)).const_mul b)
  rw [mul_one] at h
  exact h

theorem strict (ha : 0 < a) (hb : 0 ≤ b) : StrictMono (M.transform a b) :=
  fun _ _ h => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
    (mul_le_mul_of_nonneg_left (M.slope_le (exp_pos _).le (Real.exp_le_exp.mpr h.le)) hb)

theorem onto (ha : 0 < a) (hb : 0 ≤ b) : Function.Surjective (M.transform a b) := by
  intro x
  let y := min 0 ((x - b * M.slope 1) / a)
  have h₁ : a * y ≤ x - b * M.slope 1 := by
    rw [mul_comm,← le_div_iff₀ ha]
    exact min_le_right _ _
  have h₂ : b * M.slope (exp y) ≤ b * M.slope 1 :=
    mul_le_mul_of_nonneg_left
      (M.slope_le (exp_pos _).le (exp_le_one_iff.mpr (min_le_left _ _))) hb
  have hl : M.transform a b y ≤ x := by unfold transform; linarith only [h₁,h₂]
  have hu : x ≤ M.transform a b (x/a) := by
    rw [transform,mul_div_cancel₀ x ha.ne']
    exact le_add_of_nonneg_right (mul_nonneg hb (M.slope_nonneg (exp_pos _).le))
  exact intermediate_value_univ₂ (M.transform_smooth a b).continuous continuous_const hl hu

theorem right_inv (ha : 0 < a) (hb : 0 ≤ b) (x : ℝ) :
    M.transform a b (M.inverse a b x) = x :=
  Function.rightInverse_invFun (M.onto ha hb) x

theorem left_inv (ha : 0 < a) (hb : 0 ≤ b) (x : ℝ) :
    M.inverse a b (M.transform a b x) = x :=
  Function.leftInverse_invFun (M.strict ha hb).injective x

theorem inverse_smooth (ha : 0 < a) (hb : 0 ≤ b) : ContDiff ℝ ∞ (M.inverse a b) := by
  let e := ((M.strict ha hb).orderIsoOfSurjective (M.transform a b) (M.onto ha hb)).toHomeomorph
  have he : M.inverse a b = e.symm := by
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    exact M.right_inv ha hb x
  rw [he]
  refine e.contDiff_symm_deriv (fun x => ?_) (M.transform_deriv a b) (M.transform_smooth a b)
  exact (add_pos_of_pos_of_nonneg ha (mul_nonneg hb
    (mul_nonneg (M.curvature_nonneg (exp_pos _).le) (exp_pos _).le))).ne'

end ShiftMix

end

end Existence

end JabinWang
