import JabinWang.ShiftedTrial

/-!
# The time derivative of the mixed entropy conjugate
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

theorem differentiable_time (x : Config N d) (hs : s ∈ Icc 0 T) :
    DifferentiableAt ℝ (fun t => D.density (t,x)) s := by
  have h := D.M.implicit_differentiable (u := fun t => D.u.val (t,x))
    (y := fun t => D.Y (t,x)) (D.A_pos s) (D.B_pos s).le
    (D.A_deriv hs).differentiableAt (D.B_deriv s).differentiableAt
    (Existence.differentiable_time D.u.moving (s,x))
    (D.Y_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    (fun t => D.M.right_inv (D.A_pos t) (D.B_pos t).le _)
  exact Real.differentiable_exp.differentiableAt.comp s h

theorem entropy_deriv (hp : 0 < p) : HasDerivAt entropy (log p) p := by
  have hh := (((hasDerivAt_id' p).fun_mul (Real.hasDerivAt_log hp.ne')).fun_sub
    (hasDerivAt_id' p)).add_const 1
  simpa only [entropy,one_mul,mul_inv_cancel₀ hp.ne',add_sub_cancel_right] using hh

def primitive (z : SpaceTime N d) :=
  D.density z * D.u.val z - D.A z.1 * entropy (D.density z) - D.B z.1 * D.M.cost (D.density z)

def temporal (z : SpaceTime N d) :=
  D.density z * dt D.u.val z + entropy (D.density z) * D.h.a z.1 +
    D.rate * D.B z.1 * D.M.cost (D.density z)

theorem time_identity (x : Config N d) (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun t => D.primitive (t,x)) (D.temporal (s,x)) s := by
  have hd : HasDerivAt (fun t => D.u.val (t,x)) (dt D.u.val (s,x)) s :=
    (Existence.differentiable_time D.u.moving (s,x)).hasDerivAt
  have hp := (D.differentiable_time x hs).hasDerivAt
  have hh := (entropy_deriv (D.positive (s,x))).comp s hp
  have he := (D.M.cost_deriv (D.positive (s,x)).le).comp s hp
  have h := ((hp.fun_mul hd).fun_sub ((D.A_deriv hs).fun_mul hh)).fun_sub
    ((D.B_deriv s).fun_mul he)
  convert h using 1
  simp only [temporal,Function.comp_apply]
  rw [← D.identity (s,x)]
  ring

theorem entropy_continuous : Continuous (fun z => entropy (D.density z)) :=
  ((D.continuous.mul (D.continuous.log fun z => (D.positive z).ne')).sub D.continuous).add
    continuous_const

theorem cost_continuous : Continuous (fun z => D.M.cost (D.density z)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (D.M.cost_deriv (D.positive x).le).continuousAt.comp D.continuous.continuousAt

theorem temporal_continuous : Continuous D.temporal :=
  ((D.continuous.mul D.u.moving.time).add
    (D.entropy_continuous.mul (D.h.continuous.comp continuous_fst))).add
      ((continuous_const.mul (D.B_continuous.comp continuous_fst)).mul D.cost_continuous)

theorem temporal_integrable : Integrable D.temporal (region N d T) :=
  (region_top D.temporal_continuous.measurable D.temporal_continuous.continuousOn).integrable le_top

end ShiftTrial

end

end Existence

end JabinWang
