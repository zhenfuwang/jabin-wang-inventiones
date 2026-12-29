import JabinWang.JFA.GridFamily
import JabinWang.ExistenceActionLimit

/-!
# Removing strict positivity from the compactness argument

Adding the mesh size on a finite reference space preserves the
entropy bound up to a fixed constant and decreases each action.
The added mass tends to zero weakly. This permits the use of the
compactness lemmas for strictly positive trials, also in vacuum.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped ENNReal Topology

theorem entropy_shift {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hle : a ≤ 1) :
    Existence.entropy (x+a) ≤ 2 * Existence.entropy x + 4 * x + 3 := by
  have hp : 0 < x+a := by positivity
  rcases le_total x 1 with h|h
  · have hl := Real.log_le_sub_one_of_pos hp
    have he := mul_le_mul_of_nonneg_left (show Real.log (x+a) ≤ 1 by linarith) hp.le
    rw [Existence.entropy]
    linarith [entropy_nonneg hx]
  have hxp := zero_lt_one.trans_le h
  have he := Real.log_le_log hp (show x+a ≤ 2*x by linarith)
  rw [Real.log_mul (by norm_num) hxp.ne'] at he
  have h1 : Real.log (x+a) ≤ 1 + Real.log x := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h2 := mul_le_mul (show x+a ≤ 2*x by linarith) h1
    (Real.log_nonneg (by linarith)) (by positivity)
  unfold Existence.entropy
  linarith

theorem action_shift {x w a : ℝ} (hx : 0 ≤ x) (hz : x = 0 → w = 0) (ha : 0 < a) :
    action (x+a) w ≤ action x w := by
  rcases hx.eq_or_lt with h|h
  · simp [action,hz h.symm]
  exact div_le_div_of_nonneg_left (sq_nonneg _) h (le_add_of_nonneg_right ha.le)

variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} [IsFiniteMeasure m]
    {u : State m J}

def shifted (u : State m J) (n : ℕ) : State m J where
  p y := u.p y + mesh n
  w := u.w
  nonneg y := add_nonneg (u.nonneg y) (mesh_pos _).le
  measurable := u.measurable.add_const _
  field := u.field
  mass := u.mass.add (integrable_const _)
  current := u.current

theorem shifted_entropy (hf : u.FiniteCost) (n : ℕ) :
    Integrable (shifted u n).H m ∧
      (∫ y, (shifted u n).H y ∂m) ≤
        2*(∫ y, u.H y ∂m) + 4*(∫ y, u.p y ∂m) + 3*m.real univ := by
  have hi : Integrable (fun y => 2*u.H y + 4*u.p y) m :=
    (hf.entropy.const_mul 2).add (u.mass.const_mul 4)
  have hj : Integrable (fun y => 2*u.H y + 4*u.p y + 3) m := hi.add (integrable_const _)
  have h (y) : (shifted u n).H y ≤ 2*u.H y + 4*u.p y + 3 :=
    entropy_shift (u.nonneg y) (mesh_pos n) (mesh_le n)
  have he := hj.mono' (shifted u n).H_measurable.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_of_nonneg ((shifted u n).H_nonneg y)).le.trans (h y))
  refine ⟨he,(integral_mono he hj h).trans_eq ?_⟩
  rw [integral_add hi (integrable_const _),integral_add (hf.entropy.const_mul _)
    (u.mass.const_mul _),integral_const_mul,integral_const_mul,integral_const,smul_eq_mul,
    mul_comm (m.real univ)]

theorem shifted_action (hf : u.FiniteCost) (n : ℕ) (j : J) :
    (shifted u n).I j ≤ᵐ[m] u.I j :=
  (hf.vacuum j).mono fun y hy => action_shift (u.nonneg y) hy (mesh_pos n)

def positiveTrial (u : State m J) (hf : u.FiniteCost) (n : ℕ) : Trial m J where
  toState := shifted u n
  positive _ := add_pos_of_nonneg_of_pos (u.nonneg _) (mesh_pos n)
  entropy := (shifted_entropy hf n).1
  action j := (hf.action j).mono' ((shifted u n).I_measurable j).aestronglyMeasurable
    ((shifted_action hf n j).mono fun y hy =>
      (Real.norm_of_nonneg ((shifted u n).I_nonneg j y)).le.trans hy)

theorem shifted_convergence {v : ℕ → State m J} {q : State m J}
    (hc : Converges m refinement (fun n => shifted (v n) n) q) :
    Converges m refinement v q := by
  refine ⟨?_,hc.field⟩
  intro f hf
  have h := (hc.density f hf).sub (mesh_limit.mul_const (∫ y, f y ∂m))
  rw [zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards with n
  have hi : Integrable (fun y => (v n).p y * f y) m := (v n).mass.mul_of_top_left hf
  simp only [shifted,add_mul]
  rw [integral_add hi ((hf.integrable le_top).const_mul _),integral_const_mul,add_sub_cancel_right]

end
end JabinWang.JFA.Split
