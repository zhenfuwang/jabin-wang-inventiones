import JabinWang.ShiftedParameters
import JabinWang.ExistenceTest

/-!
# A strictly positive trial for an arbitrary finite family of shifted constraints
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

structure ShiftTrial (N d : ℕ) (T : ℝ) where
  u : Test N d T
  h : TimeWeight T
  M : ShiftMix
  rate : ℝ

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

/-- A positive extension to all times which agrees locally with the
tail of the time weight throughout the closed time interval. -/
def A (s : ℝ) := max (D.h.tail s) (D.h.b / 2)
def B (s : ℝ) := exp (-D.rate * s)

theorem A_pos (s : ℝ) : 0 < D.A s := lt_max_of_lt_right (half_pos D.h.positive)
theorem B_pos (s : ℝ) : 0 < D.B s := exp_pos _

theorem A_continuous : Continuous D.A := D.h.tail_continuous.max continuous_const
theorem B_continuous : Continuous D.B := Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem A_near (hs : s ∈ Icc 0 T) : D.A =ᶠ[𝓝 s] D.h.tail := by
  have hb : D.h.b / 2 < D.h.tail s := by
    refine (half_lt_self D.h.positive).trans_le ?_
    rw [TimeWeight.tail,intervalIntegral.integral_of_le hs.2]
    exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioc
      fun r hr => D.h.nonneg r ⟨hs.1.trans hr.1.le,hr.2⟩)
  filter_upwards [D.h.tail_continuous.continuousAt.eventually (lt_mem_nhds hb)] with x hx
  exact max_eq_left (le_of_lt hx)

theorem A_eq (hs : s ∈ Icc 0 T) : D.A s = D.h.tail s := (D.A_near hs).eq_of_nhds

theorem A_deriv (hs : s ∈ Icc 0 T) : HasDerivAt D.A (-D.h.a s) s :=
  (D.h.derivative s).congr_of_eventuallyEq (D.A_near hs)

theorem B_deriv (s : ℝ) : HasDerivAt D.B (-D.rate * D.B s) s := by
  have h := ((hasDerivAt_id' s).const_mul (-D.rate)).exp
  rw [mul_one,mul_comm _ (-D.rate)] at h
  exact h

def Y (z : SpaceTime N d) := D.M.inverse (D.A z.1) (D.B z.1) (D.u.val z)

def density (z : SpaceTime N d) := exp (D.Y z)

theorem Y_continuous : Continuous D.Y :=
  D.M.inverse_continuous (fun z => D.A_pos z.1) (fun z => (D.B_pos z.1).le)
    (D.A_continuous.comp continuous_fst) (D.B_continuous.comp continuous_fst)
    D.u.moving.smooth.continuous

theorem continuous : Continuous D.density := Real.continuous_exp.comp D.Y_continuous

theorem positive (z : SpaceTime N d) : 0 < D.density z := exp_pos _

theorem identity (z : SpaceTime N d) :
    D.A z.1 * log (D.density z) + D.B z.1 * D.M.slope (D.density z) = D.u.val z := by
  rw [density,log_exp]
  exact D.M.right_inv (D.A_pos _) (D.B_pos _).le _

theorem joint (s : ℝ) : JointPeriodicTest (fun x => D.density (s,x)) := by
  apply joint_of_periodic
  · exact Real.contDiff_exp.comp ((D.M.inverse_smooth (D.A_pos s) (D.B_pos s).le).comp
      (D.u.moving.slice s).1)
  intro a x
  simp only [density,Y,D.u.moving.periodic s a x]

end ShiftTrial

end

end Existence

end JabinWang
