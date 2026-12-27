import JabinWang.ExistenceConfiguration

/-!
# Spatial calculus for the exponential trial

At the chosen trial the weak balance cancels the entropy production. The two spatial chain rules identify the remaining matrix term with a Hessian.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

namespace Test
variable (u : Test N d T) (h : TimeWeight T)

noncomputable def profile (z : SpaceTime N d) := Real.exp (u.val z / h.tail z.1)

theorem profile_pos (z) : 0 < u.profile h z := Real.exp_pos _

theorem profile_joint (s : ℝ) : JointPeriodicTest (fun x => u.profile h (s,x)) := by
  apply joint_of_periodic
  · exact Real.contDiff_exp.comp ((u.moving.slice s).1.div_const (h.tail s))
  intro a x
  exact congrArg (fun r => Real.exp (r / h.tail s)) (u.moving.periodic s a x)

theorem profile_top : MemLp (u.profile h) ∞ (region N d T) := by
  have hc := u.moving.smooth.continuous
  have hg : Continuous (fun z : SpaceTime N d => h.tail z.1) :=
    h.tail_continuous.comp continuous_fst
  have hi : ContinuousOn (fun z => u.val z / h.tail z.1) (Icc 0 T ×ˢ Icc (0 : Config N d) 1) :=
    hc.continuousOn.div hg.continuousOn fun _ hz => (h.tail_pos hz.1).ne'
  exact region_top (hc.measurable.div hg.measurable).exp
    (Real.continuous_exp.comp_continuousOn hi)

theorem profile_dx (i : Fin N) (a : Fin d) (z : SpaceTime N d) :
    dx i a (u.profile h) z = u.profile h z * (dx i a u.val z / h.tail z.1) := by
  have hd := (u.moving.slice z.1).1.differentiable (by simp) z.2
  unfold dx jointPartial profile
  simp only [div_eq_mul_inv]
  erw [fderiv_exp (hd.mul_const _), fderiv_mul_const hd]
  simp [mul_comm]

theorem profile_dx_top (i : Fin N) (a : Fin d) :
    MemLp (dx i a (u.profile h)) ∞ (region N d T) := by
  have hc := (dx_moving u.moving i a).smooth.continuous
  have hg : Continuous (fun z : SpaceTime N d => h.tail z.1) :=
    h.tail_continuous.comp continuous_fst
  simp_rw [funext (u.profile_dx h i a)]
  exact bounded_product (u.profile_top h) (region_top (hc.measurable.div hg.measurable)
    (hc.continuousOn.div hg.continuousOn fun _ hz => (h.tail_pos hz.1).ne'))

theorem scaled_dx (i : Fin N) (a : Fin d) {z : SpaceTime N d} (hz : z.1 ∈ Icc 0 T) :
    dx i a (u.profile h) z * h.tail z.1 = u.profile h z * dx i a u.val z := by
  rw [u.profile_dx, mul_assoc, div_mul_cancel₀ _ (h.tail_pos hz).ne']

theorem scaled_hessian (i : Fin N) (a j : Fin d) {z : SpaceTime N d}
    (hz : z.1 ∈ Icc 0 T) :
    dx i j (dx i a (u.profile h)) z * h.tail z.1 =
      u.profile h z * dx i j (dx i a u.val) z +
        dx i j (u.profile h) z * dx i a u.val z := by
  have he : (fun x => dx i a (u.profile h) (z.1,x) * h.tail z.1) =
      (fun x => u.profile h (z.1,x) * dx i a u.val (z.1,x)) :=
    funext fun x => u.scaled_dx h i a (z := (z.1,x)) hz
  have ha := (partial_joint (u.profile_joint h z.1) i a).1.differentiable (by simp) z.2
  have hb := (u.profile_joint h z.1).1.differentiable (by simp) z.2
  have hc := (partial_joint (u.moving.slice z.1) i a).1.differentiable (by simp) z.2
  have hd := congrArg (fun f => fderiv ℝ f z.2 (Pi.single i (Pi.single j 1))) he
  dsimp only at hd
  erw [fderiv_mul_const ha, fderiv_mul hb hc] at hd
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul] at hd
  rw [mul_comm, mul_comm (dx i j (u.profile h) z)]
  exact hd

end Test

end JabinWang.Existence
