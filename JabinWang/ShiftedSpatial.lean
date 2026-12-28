import JabinWang.ShiftedTrial

/-!
# Spatial derivatives of the density and its mixed pressure
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

/-- The coefficient of the density derivative in the combined test. -/
def multiplier (z : SpaceTime N d) :=
  D.A z.1 * (D.density z)⁻¹ + D.B z.1 * D.M.curvature (D.density z)

theorem multiplier_pos (z : SpaceTime N d) : 0 < D.multiplier z :=
  add_pos_of_pos_of_nonneg (mul_pos (D.A_pos _) (inv_pos.mpr (D.positive z)))
    (mul_nonneg (D.B_pos _).le (D.M.curvature_nonneg (D.positive _).le))

theorem multiplier_continuous : Continuous D.multiplier := by
  have hc : Continuous (fun z => D.M.curvature (D.density z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (D.M.curvature_continuous (D.positive z).le).comp D.continuous.continuousAt
  exact ((D.A_continuous.comp continuous_fst).mul
    (D.continuous.inv₀ fun z => (D.positive z).ne')).add
      ((D.B_continuous.comp continuous_fst).mul hc)

theorem dx_identity (i : Fin N) (j : Fin d) (z : SpaceTime N d) :
    dx i j D.u.val z = D.multiplier z * dx i j D.density z := by
  have hh : HasDerivAt (fun p => D.A z.1 * log p + D.B z.1 * D.M.slope p)
      (D.multiplier z) (D.density z) :=
    ((Real.hasDerivAt_log (D.positive z).ne').const_mul _).fun_add
      ((D.M.slope_deriv (D.positive z).le).const_mul _)
  have hd := hh.comp_hasFDerivAt z.2 ((D.joint z.1).1.differentiable (by simp) z.2).hasFDerivAt
  have he : (fun x => D.u.val (z.1,x)) =
      (fun p => D.A z.1 * log p + D.B z.1 * D.M.slope p) ∘
        (fun x => D.density (z.1,x)) := funext fun _ => (D.identity _).symm
  unfold dx jointPartial
  rw [he,hd.fderiv]
  simp

theorem dx_continuous (i : Fin N) (j : Fin d) : Continuous (dx i j D.density) := by
  have he : dx i j D.density = fun z => dx i j D.u.val z / D.multiplier z := by
    funext z
    rw [D.dx_identity,mul_div_cancel_left₀ _ (D.multiplier_pos z).ne']
  rw [he]
  exact (dx_moving D.u.moving i j).smooth.continuous.div D.multiplier_continuous
    (fun z => (D.multiplier_pos z).ne')

def potential (z : SpaceTime N d) :=
  D.A z.1 * D.density z + D.B z.1 * D.M.pressure (D.density z)

theorem potential_joint (s : ℝ) : JointPeriodicTest (fun x => D.potential (s,x)) := by
  have hd := D.joint s
  apply joint_of_periodic
  · have h : ContDiff ℝ ∞ (fun x => D.M.pressure (D.density (s,x))) :=
      contDiff_iff_contDiffAt.mpr fun x =>
        (D.M.pressure_smooth (D.positive (s,x)).le).comp (f := fun y => D.density (s,y))
          (g := D.M.pressure) x hd.1.contDiffAt
    dsimp only [potential]
    exact (contDiff_const.mul hd.1).add (contDiff_const.mul h)
  intro a x
  simp only [potential,hd.2.1 a x]

theorem potential_dx (i : Fin N) (j : Fin d) (z : SpaceTime N d) :
    dx i j D.potential z = D.density z * dx i j D.u.val z := by
  have hh : HasDerivAt (fun p => D.A z.1 * p + D.B z.1 * D.M.pressure p)
      (D.density z * D.multiplier z) (D.density z) := by
    convert ((hasDerivAt_id' (D.density z)).const_mul (D.A z.1)).fun_add
      ((D.M.pressure_deriv (D.positive z).le).const_mul (D.B z.1)) using 1
    unfold multiplier
    have h := D.positive z
    field_simp
  have hd := hh.comp_hasFDerivAt z.2 ((D.joint z.1).1.differentiable (by simp) z.2).hasFDerivAt
  rw [D.dx_identity]
  unfold dx jointPartial potential
  erw [hd.fderiv]
  simp [mul_assoc]

end ShiftTrial

end

end Existence

end JabinWang
