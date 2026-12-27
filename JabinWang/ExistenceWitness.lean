import JabinWang.ExistenceProfile
import JabinWang.ExistenceGradient

/-!
# An admissible exponential density for every test
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

namespace Test

variable (u : Test N d T) (h : TimeWeight T)

theorem profile_meas : Measurable (u.profile h) :=
  (u.moving.smooth.continuous.measurable.div
    (h.tail_continuous.measurable.comp measurable_fst)).exp

theorem derivative_meas (i : Fin N) (j : Fin d) : Measurable (dx i j (u.profile h)) := by
  rw [funext (u.profile_dx h i j)]
  exact (u.profile_meas h).mul ((dx_moving u.moving i j).smooth.continuous.measurable.div
    (h.tail_continuous.measurable.comp measurable_fst))

theorem entropy_top : MemLp (fun z => entropy (u.profile h z)) ∞ (region N d T) := by
  have hn : MemLp (fun z => Real.log (u.profile h z)) ∞ (region N d T) := by
    simp only [profile, Real.log_exp]
    exact region_top (u.moving.smooth.continuous.measurable.div
      (h.tail_continuous.measurable.comp measurable_fst))
      (u.moving.smooth.continuous.continuousOn.div
        (h.tail_continuous.comp continuous_fst).continuousOn fun _ hz => (h.tail_pos hz.1).ne')
  have hp := u.profile_top h
  exact ((bounded_product hp hn).sub hp).add (memLp_top_const 1)

theorem action_top (i : Fin N) (j : Fin d) :
    MemLp (fun z => action (u.profile h z) (dx i j (u.profile h) z)) ∞ (region N d T) := by
  have hk : MemLp (fun z => dx i j u.val z / h.tail z.1) ∞ (region N d T) := by
    have hc := (dx_moving u.moving i j).smooth.continuous
    exact region_top (hc.measurable.div (h.tail_continuous.measurable.comp measurable_fst))
      (hc.continuousOn.div (h.tail_continuous.comp continuous_fst).continuousOn
        fun _ hz => (h.tail_pos hz.1).ne')
  have he (z) : action (u.profile h z) (dx i j (u.profile h) z) =
      dx i j (u.profile h) z * (dx i j u.val z / h.tail z.1) := by
    rw [action, sq, div_eq_iff (u.profile_pos h z).ne', mul_assoc,
      mul_comm (dx i j u.val z / h.tail z.1), ← u.profile_dx]
  simp_rw [he]
  exact bounded_product (u.profile_dx_top h i j) hk

noncomputable def witness : Trial (region N d T) (Axis N d) where
  p := u.profile h
  w j := dx j.1 j.2 (u.profile h)
  nonneg z := (u.profile_pos h z).le
  measurable := u.profile_meas h
  field j := u.derivative_meas h j.1 j.2
  mass := (u.profile_top h).integrable (by simp)
  current j := (u.profile_dx_top h j.1 j.2).integrable (by simp)
  positive := u.profile_pos h
  entropy := (u.entropy_top h).integrable (by simp)
  action j := (u.action_top h j.1 j.2).integrable (by simp)

theorem witness_gradient : Gradient (u.witness h).toState :=
  gradient_smooth _ (u.profile_joint h) (fun _ _ => rfl)

end Test

end JabinWang.Existence
