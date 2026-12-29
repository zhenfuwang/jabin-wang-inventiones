import JabinWang.JFA.PositiveApproximation
import JabinWang.JFA.JointTraces

/-!
# Weak compactness and local lower semicontinuity of the action

These estimates apply to nonnegative approximating densities. The
signed fields vanish on vacuum in the limit. Indicators are allowed
as weights, so no exceptional time is needed when restricting an
action bound to a prefix of a cylinder.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y}
    {v : ℕ → State m J} {q : State m J}

structure UniformCost (v : ℕ → State m J) : Prop where
  finite : ∀ n, (v n).FiniteCost
  mass : ∃ A, ∀ n, (∫ y, (v n).p y ∂m) ≤ A
  entropy : ∃ E, ∀ n, (∫ y, (v n).H y ∂m) ≤ E
  action : ∃ C, ∀ n j, (∫ y, (v n).I j y ∂m) ≤ C

structure ActionLimit (v : ℕ → State m J) (q : State m J) : Prop where
  weak : Converges m refinement v q
  integrable : ∀ j, Integrable (q.I j) m
  vacuum : ∀ j, ∀ᵐ y ∂m, q.p y = 0 → q.w j y = 0
  lower : ∀ j S, MeasurableSet S →
    Lower refinement (fun n => ∫ y in S, (v n).I j y ∂m) (∫ y in S, q.I j y ∂m)

variable [IsFiniteMeasure m]

def regularTrials (v : ℕ → State m J) (h : UniformCost v) (n : ℕ) :=
  positiveTrial (v n) (h.finite n) n

theorem trial_control (h : UniformCost v) :
    ∃ K, Control refinement (regularTrials v h) K := by
  obtain ⟨A,hA⟩ := h.mass
  obtain ⟨E,hE⟩ := h.entropy
  obtain ⟨C,hC⟩ := h.action
  let K := max 0 (max (A + m.real univ) (max (2*E + 4*A + 3*m.real univ) C))
  have h1 : A + m.real univ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 2*E + 4*A + 3*m.real univ ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h3 : C ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨K, le_max_left _ _,Eventually.of_forall fun n => ?_,
    Eventually.of_forall fun n => ?_,fun j => Eventually.of_forall fun n => ?_⟩
  · change (∫ y, (v n).p y + mesh n ∂m) ≤ K
    rw [integral_add (v n).mass (integrable_const _),integral_const,smul_eq_mul]
    exact (add_le_add (hA n) (mul_le_of_le_one_right (by positivity) (mesh_le n))).trans h1
  · exact (shifted_entropy (h.finite n) n).2.trans (by linarith [hE n,hA n])
  · exact (integral_mono_ae ((regularTrials v h n).action j) ((h.finite n).action j)
      (shifted_action (h.finite n) n j)).trans ((hC n j).trans h3)

omit [IsFiniteMeasure m] in
theorem local_action_lower {u : ℕ → Trial m J}
    (hc : Converges m refinement (fun n => (u n).toState) q)
    (j : J) {S : Set Y} (hs : MeasurableSet S) :
    Lower refinement (fun n => ∫ y in S, (u n).I j y ∂m) (∫ y in S, q.I j y ∂m) := by
  let a := S.indicator (fun _ => (1:ℝ))
  have ha : Weight m a :=
    ⟨measurable_const.indicator hs,indicator_top hs,ae_of_all _ fun y => by
      by_cases hy : y ∈ S <;> simp [a,hy]⟩
  have he (f : Y → ℝ) : (∫ y, f y * a y ∂m) = ∫ y in S, f y ∂m := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun y => by by_cases hy : y ∈ S <;> simp [a,hy])
  simpa only [he] using (action_minorants hc ha j).lower

theorem uniform_cost_compact (h : UniformCost v) : ∃ q, ActionLimit v q := by
  let u := regularTrials v h
  obtain ⟨K,hK⟩ := trial_control h
  obtain ⟨q,hq⟩ := hK.compact
  refine ⟨q,shifted_convergence hq,?_,hK.vacuum hq,?_⟩
  · intro j
    have hm := action_minorants hq Weight.one j
    simp only [mul_one] at hm
    exact (hm.bound (hK.action j)).1
  · intro j S hs a ha
    filter_upwards [local_action_lower hq j hs a ha] with n hn
    exact hn.trans_le (integral_mono_ae ((u n).action j).integrableOn
      ((h.finite n).action j).integrableOn
      (ae_restrict_of_ae (shifted_action (h.finite n) n j)))

end
end JabinWang.JFA.Split
