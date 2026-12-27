import JabinWang.ExistenceProfile
import JabinWang.ExistenceTest

/-!
# The time derivative in the single-test construction
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

namespace Test
variable (u : Test N d T) (h : TimeWeight T)

/-- The constant in the convex entropy gives the second term in this primitive. -/
noncomputable def primitive (x : Config N d) (s : ℝ) := h.tail s * (u.profile h (s,x) - 1)

noncomputable def temporal (z : SpaceTime N d) :=
  u.profile h z * dt u.val z + entropy (u.profile h z) * h.a z.1

theorem time_identity (x : Config N d) (hs : s ∈ Icc 0 T) :
    HasDerivAt (u.primitive h x) (u.temporal h (s,x)) s := by
  have ha := h.derivative s
  have hn := (h.tail_pos hs).ne'
  have hd : HasDerivAt (fun t => u.val (t,x)) (dt u.val (s,x)) s :=
    (differentiable_time u.moving (s,x)).hasDerivAt
  have hp := ((hd.div ha hn).exp).sub_const 1
  convert ha.mul hp using 1
  unfold temporal entropy profile
  simp only [Real.log_exp, Pi.div_apply]
  field_simp
  ring

theorem temporal_continuous (x : Config N d) :
    ContinuousOn (fun t => u.temporal h (t,x)) (Icc 0 T) := by
  have hc : Continuous (fun t => u.val (t,x)) :=
    u.moving.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : Continuous (fun t => dt u.val (t,x)) :=
    u.moving.time.comp (continuous_id.prodMk continuous_const)
  have hl : ContinuousOn (fun t => u.val (t,x) / h.tail t) (Icc 0 T) :=
    hc.continuousOn.div h.tail_continuous.continuousOn fun _ ht => (h.tail_pos ht).ne'
  have hp := Real.continuous_exp.comp_continuousOn hl
  simp only [temporal, entropy, profile, Real.log_exp]
  exact (hp.mul hd.continuousOn).add
    ((((hp.mul hl).sub hp).add continuousOn_const).mul h.continuous.continuousOn)

theorem time_integral (hT : 0 ≤ T) (x : Config N d) :
    (∫ s in Ioc 0 T, u.temporal h (s,x)) = -(h.tail 0 * (u.profile h (0,x) - 1)) := by
  have hi : IntervalIntegrable (fun s => u.temporal h (s,x)) volume 0 T :=
    (u.temporal_continuous h x).intervalIntegrable_of_Icc hT
  have he : u.primitive h x T = 0 := by simp [primitive, profile, u.terminal]
  rw [← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => u.time_identity h x (by rwa [uIcc_of_le hT] at ht)) hi, he, zero_sub]
  rfl

end Test

end JabinWang.Existence
