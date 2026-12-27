import JabinWang.ExistenceConfiguration

/-!
# Spatial product rules with relative-coordinate tests
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {φ ψ : SpaceTime N d → ℝ}

theorem moving_mul (h : MovingConfiguration φ) (g : MovingConfiguration ψ) :
    MovingConfiguration (fun z => φ z * ψ z) :=
  ⟨h.smooth.mul g.smooth, fun s a x =>
    congrArg₂ (· * ·) (h.periodic s a x) (g.periodic s a x)⟩

theorem dx_mul (h : MovingConfiguration φ) (g : MovingConfiguration ψ)
    (i : Fin N) (j : Fin d) (z : SpaceTime N d) :
    dx i j (fun z => φ z * ψ z) z = φ z * dx i j ψ z + dx i j φ z * ψ z := by
  unfold dx jointPartial
  erw [fderiv_mul ((h.slice z.1).1.differentiable (by simp) z.2)
    ((g.slice z.1).1.differentiable (by simp) z.2)]
  simp [mul_comm]

theorem static {f : Config N d → ℝ} (h : JointPeriodicTest f) :
    MovingConfiguration (fun z : SpaceTime N d => f z.2) :=
  ⟨h.1.comp contDiff_snd, fun _ => h.2.1⟩

theorem moving_relative (i l : Fin N) {f : Cell d → ℝ} (h : PeriodicTest f) :
    MovingConfiguration (fun z : SpaceTime N d => f (z.2 i - z.2 l)) := by
  refine static (f := fun x : Config N d => f (x i - x l)) ?_
  refine joint_of_periodic (h.1.comp ((contDiff_apply ℝ (Cell d) i).sub
    (contDiff_apply ℝ (Cell d) l))) ?_
  intro a x
  have he : (x i + fun j => (a i j : ℝ)) - (x l + fun j => (a l j : ℝ)) =
      (x i - x l) + fun j => ((a i j - a l j : ℤ) : ℝ) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [Pi.add_apply, he]
  exact h.2 (fun j => a i j - a l j) (x i - x l)

theorem dx_relative {i l : Fin N} (hil : i ≠ l) (j : Fin d)
    {f : Cell d → ℝ} (h : PeriodicTest f) (z : SpaceTime N d) :
    dx i j (fun z => f (z.2 i - z.2 l)) z = cellPartial j f (z.2 i - z.2 l) := by
  have hh := (moving_relative i l h).slice z.1
  have he := joint_update_partial hh z.2 i j (z.2 i)
  simp only [Function.update_eq_self, Function.update_self, Function.update_of_ne hil.symm] at he
  change jointPartial i j (fun x : Config N d => f (x i - x l)) z.2 = _
  rw [← he]
  simpa only [sub_eq_add_neg] using congrFun (cellPartial_shift (φ := f) (-(z.2 l)) j) (z.2 i)

end JabinWang.Existence
