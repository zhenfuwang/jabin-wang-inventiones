import JabinWang.ExistenceGradient
import JabinWang.MarginalGradient

/-!
# Calculus of smooth periodic tests on configuration space
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace JointPeriodicTest

theorem const (c : ℝ) : JointPeriodicTest (fun _ : Config N d => c) :=
  joint_of_periodic contDiff_const (fun _ _ => rfl)

theorem mul (hf : JointPeriodicTest φ) (hg : JointPeriodicTest ψ) :
    JointPeriodicTest (fun x => φ x * ψ x) :=
  joint_of_periodic (hf.1.mul hg.1) fun a x => congrArg₂ (· * ·) (hf.2.1 a x) (hg.2.1 a x)

theorem sub (hf : JointPeriodicTest φ) (hg : JointPeriodicTest ψ) :
    JointPeriodicTest (fun x => φ x - ψ x) :=
  joint_of_periodic (hf.1.sub hg.1) fun a x => congrArg₂ (· - ·) (hf.2.1 a x) (hg.2.1 a x)

theorem add (hf : JointPeriodicTest φ) (hg : JointPeriodicTest ψ) :
    JointPeriodicTest (fun x => φ x + ψ x) :=
  joint_of_periodic (hf.1.add hg.1) fun a x => congrArg₂ (· + ·) (hf.2.1 a x) (hg.2.1 a x)

theorem pow (hf : JointPeriodicTest φ) (n : ℕ) : JointPeriodicTest (fun x => φ x ^ n) :=
  joint_of_periodic (hf.1.pow _) fun a x => congrArg (· ^ n) (hf.2.1 a x)

theorem sum {ι : Type*} [Fintype ι] {f : ι → Config N d → ℝ} (hf : ∀ i, JointPeriodicTest (f i)) :
    JointPeriodicTest (fun x => ∑ i, f i x) :=
  joint_of_periodic (ContDiff.sum fun i _ => (hf i).1)
    fun a x => Finset.sum_congr rfl fun i _ => (hf i).2.1 a x

theorem reflect (hf : JointPeriodicTest φ) (x : Config N d) :
    JointPeriodicTest (fun y => φ (x - y)) :=
  joint_of_periodic (hf.1.comp (contDiff_const.sub contDiff_id)) fun a y => by
    simp only [sub_add_eq_sub_sub, (hf.2.1 a).sub_eq]

theorem shift (hf : JointPeriodicTest φ) (z : Config N d) :
    JointPeriodicTest (fun y => φ (y + z)) :=
  joint_of_periodic (hf.1.comp (contDiff_id.add contDiff_const)) fun a y => by
    rw [add_right_comm, hf.2.1 a]

theorem integral (hf : JointPeriodicTest φ) : Integrable φ (base N d) :=
  spatial_integrable hf

theorem weighted (hf : JointPeriodicTest φ) (hi : Integrable p (base N d)) :
    Integrable (fun x => p x * φ x) (base N d) := hf.observable.weighted hi

end JointPeriodicTest

namespace PeriodicFlow

noncomputable abbrev grad (a : Axis N d) := jointPartial a.1 a.2

theorem grad_test (hf : JointPeriodicTest φ) (a : Axis N d) : JointPeriodicTest (grad a φ) :=
  partial_joint hf _ _

theorem grad_reflect (hf : JointPeriodicTest φ) (x : Config N d) (a : Axis N d) :
    grad a (fun y => φ (x - y)) = fun y => -grad a φ (x - y) := by
  funext y
  have h : HasFDerivAt (fun y => φ (x - y))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ (Config N d))) y :=
    (hf.1.differentiable (by simp) _).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  simp [grad, jointPartial, h.fderiv]

theorem grad_sub (hf : JointPeriodicTest φ) (hg : JointPeriodicTest ψ) (a : Axis N d) :
    grad a (fun x => φ x - ψ x) = fun x => grad a φ x - grad a ψ x := by
  funext x
  simp only [grad, jointPartial, fderiv_fun_sub (hf.1.differentiable (by simp) x)
    (hg.1.differentiable (by simp) x), ContinuousLinearMap.sub_apply]

theorem grad_shift (φ : Config N d → ℝ) (z : Config N d) (a : Axis N d) :
    grad a (fun x => φ (x + z)) = fun x => grad a φ (x + z) := by
  funext x
  simp only [grad, jointPartial, fderiv_comp_add_right]

theorem grad_square (hf : JointPeriodicTest φ) (a : Axis N d) :
    grad a (fun x => φ x ^ 2) = fun x => 2 * φ x * grad a φ x := by
  funext x
  simp only [sq,grad,jointPartial]
  erw [fderiv_mul (hf.1.differentiable (by simp) x) (hf.1.differentiable (by simp) x)]
  simp
  ring

theorem by_parts (hf : JointPeriodicTest φ) (hg : JointPeriodicTest ψ) (a : Axis N d) :
    (∫ x, φ x * grad a ψ x ∂base N d) = -∫ x, grad a φ x * ψ x ∂base N d := by
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add (hf.mul (grad_test hg a)).integral ((grad_test hf a).mul hg).integral]
  exact spatial_parts hf hg a.1 a.2

end PeriodicFlow

end JabinWang
