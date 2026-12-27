import JabinWang.ExistenceConfiguration

/-!
# Linear operations on smooth terminal tests
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {φ ψ : SpaceTime N d → ℝ}

theorem differentiable_time (h : MovingConfiguration φ) (z : SpaceTime N d) :
    DifferentiableAt ℝ (fun s => φ (s,z.2)) z.1 :=
  (h.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _

theorem dt_add (h : MovingConfiguration φ) (g : MovingConfiguration ψ) :
    dt (fun z => φ z + ψ z) = fun z => dt φ z + dt ψ z := by
  funext z
  exact deriv_add (differentiable_time h z) (differentiable_time g z)

theorem dt_scale (h : MovingConfiguration φ) (c : ℝ) :
    dt (fun z => c * φ z) = fun z => c * dt φ z := by
  funext z
  exact deriv_const_mul c (differentiable_time h z)

theorem dx_add (h : MovingConfiguration φ) (g : MovingConfiguration ψ) (i : Fin N) (j : Fin d) :
    dx i j (fun z => φ z + ψ z) = fun z => dx i j φ z + dx i j ψ z := by
  funext z
  unfold dx jointPartial
  erw [fderiv_add ((h.slice z.1).1.differentiable (by simp) z.2)
    ((g.slice z.1).1.differentiable (by simp) z.2)]
  rfl

theorem dx_scale (h : MovingConfiguration φ) (c : ℝ) (i : Fin N) (j : Fin d) :
    dx i j (fun z => c * φ z) = fun z => c * dx i j φ z := by
  funext z
  unfold dx jointPartial
  erw [fderiv_const_smul ((h.slice z.1).1.differentiable (by simp) z.2) c]
  rfl

theorem dx_time (i : Fin N) (j : Fin d) (a : ℝ → ℝ) :
    dx i j (fun z : SpaceTime N d => a z.1) = fun _ => 0 := by
  funext z
  simp [dx, jointPartial]

namespace Test
variable (u v : Test N d T)

noncomputable def add : Test N d T where
  val z := u.val z + v.val z
  moving := ⟨u.moving.smooth.add v.moving.smooth, fun s a x =>
    congrArg₂ (· + ·) (u.moving.periodic s a x) (v.moving.periodic s a x)⟩
  terminal x := by simp [u.terminal,v.terminal]

noncomputable def scale (c : ℝ) : Test N d T where
  val z := c * u.val z
  moving := ⟨contDiff_const.mul u.moving.smooth, fun s a x =>
    congrArg (c * ·) (u.moving.periodic s a x)⟩
  terminal x := by simp [u.terminal]

noncomputable def time (N d : ℕ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ht : a T = 0) :
    Test N d T where
  val z := a z.1
  moving := ⟨ha.comp contDiff_fst, fun _ _ _ => rfl⟩
  terminal _ := ht

end Test

end JabinWang.Existence
