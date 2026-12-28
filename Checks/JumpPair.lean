import Checks.JumpDivergence
import Checks.LinePair
import JabinWang.SmoothSection

/-!
# A positive correlated perturbation of the uniform law
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Jump
noncomputable section

def weight (x : Cell 2) : ℝ := 1 - verticalMode x

def joint (x : Fin 2 → Cell 2) := weight (x 0 - x 1)

theorem test : PeriodicTest weight :=
  ⟨contDiff_const.sub verticalMode_test.1,fun b x =>
    congrArg (1 - ·) (verticalMode_test.2 b x)⟩

theorem joint_test : JointPeriodicTest joint := (JointPeriodicTest.const 1).sub pairMode_test

theorem pos (x : Fin 2 → Cell 2) : 0 < joint x := by
  apply sub_pos.mpr
  unfold verticalMode cosinePotential
  exact (div_lt_one (by positivity)).mpr ((Real.cos_le_one _).trans_lt (by linarith [two_le_pi]))

theorem mass : (∫ x, joint x ∂Measure.pi fun _ => torusVolume 2) = 1 := by
  unfold joint
  rw [test.integral_relative]
  have hm : ∫ x, cosinePotential (1 : Fin 2) x ∂torusVolume 2 = 0 := by
    simpa [repulsiveCosine,integral_neg] using repulsive_mean (1 : Fin 2)
  unfold weight
  rw [integral_sub (integrable_const _) verticalMode_test.integrable]
  simp [verticalMode,integral_div,hm]

theorem even (x : Cell 2) : weight (-x) = weight x := by
  simp [weight,verticalMode,cosinePotential]

theorem action : lineKernel 0 weight = -(1 / (2 * π)) := by
  have he (x : ℝ) : weight (MeasurableEquiv.finTwoArrow.symm (x,0)) = 1 - 1 / (2 * π) := by
    simp [weight,verticalMode,cosinePotential]
  have hm := test.integral_relative.symm.trans mass
  simp only [lineKernel,if_true,he,hm]
  simp

theorem direct {f : Cell 2 → ℝ} (hf : PeriodicTest f) :
    (∫ x : Fin 2 → Cell 2, joint x * f (x 0 - x 1) ∂Measure.pi fun _ => torusVolume 2) =
      (∫ y, f y * weight y ∂torusVolume 2) := by
  have ht : PeriodicTest (fun y => f y * weight y) :=
    ⟨hf.1.mul test.1,fun b x => congrArg₂ (· * ·) (hf.2 b x) (test.2 b x)⟩
  simpa only [joint,mul_comm] using ht.integral_relative

theorem reverse {f : Cell 2 → ℝ} (hf : PeriodicTest f) :
    (∫ x : Fin 2 → Cell 2, joint x * f (x 1 - x 0) ∂Measure.pi fun _ => torusVolume 2) =
      (∫ y, f y * weight y ∂torusVolume 2) := by
  have ht : PeriodicTest (fun y => f (-y)) := by
    refine ⟨hf.1.comp contDiff_id.neg,?_⟩
    intro b x
    change f (-(x + fun j => (b j : ℝ))) = f (-x)
    rw [neg_add_rev,add_comm]
    simpa only [Pi.neg_def,Int.cast_neg] using hf.2 (-b) (-x)
  have hp (b : Fin 2 → ℤ) : Function.Periodic (fun y => f y * weight y)
      (fun j => (b j : ℝ)) := fun y => congrArg₂ (· * ·) (hf.2 b y) (test.2 b y)
  have hu := integral_cell_sub hp 0
  simp only [zero_sub,even] at hu
  simpa only [neg_sub] using (direct ht).trans hu

end
end Checks.Jump
end JabinWang
