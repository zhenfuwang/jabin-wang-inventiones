import JabinWang.ExistencePenalty
import JabinWang.ExistenceBudget
import JabinWang.ExistenceProblem

/-!
# The weighted entropy and weak balance constraints
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J Y : Type*} [Fintype J] {T S : ℝ}
  {D : State (slab μ T) J → Prop} {P : Production (slab μ T) J}
  {R : Y → State (slab μ T) J → ℝ}

/-- Testing with a scalar multiple of time minus the horizon detects mass.
The single-test witness can depend on both the balance and the entropy test. -/
structure Balance (S : ℝ) (P : Production (slab μ T) J)
    (D : State (slab μ T) J → Prop)
    (R : Y → State (slab μ T) J → ℝ) : Prop where
  time : 0 ≤ T
  domain : Domain D
  observable : ∀ y, Observable (R y)
  add : ∀ y z, ∃ t, ∀ u, R t u = R y u + R z u
  mul : ∀ y (c : ℝ), ∃ t, ∀ u, R t u = c * R y u
  mass : ∀ c : ℝ, ∃ t, ∀ u, R t u = c * ((∫ z, u.p z ∂slab μ T) - T)
  single : ∀ (y : Y) (h : TimeWeight T), ∃ u : Trial (slab μ T) J,
    D u.toState ∧ R y u.toState + P.penalty S h u.toState ≤ 0

namespace Balance

noncomputable def constraint (S : ℝ) (P : Production (slab μ T) J)
    (R : Y → State (slab μ T) J → ℝ) (y : Y × TimeWeight T) (v : State (slab μ T) J) :=
  R y.1 v + P.penalty S y.2 v

theorem control (h : Balance S P D R) (l : Filter (Trial (slab μ T) J))
    (he : ∀ y, ∀ᶠ u in l, constraint S P R y u.toState ≤ 1) : ∃ B, Control l id B := by
  obtain ⟨K, hk⟩ := P.coercive
  obtain ⟨y, hy⟩ := h.mass (K + 1)
  obtain ⟨z, hz⟩ := h.mass 0
  let w := TimeWeight.constant T zero_le_one zero_lt_one
  refine hk.control (w.tail_weight μ) (R := 1 + T) (add_nonneg zero_le_one h.time) ?_
    (B₁ := 1 + S + (K + 1) * T) (B₂ := 1 + (1 + T) * S) ?_ ?_
  · filter_upwards [slab_time μ T] with x hx
    simp only [w, TimeWeight.tail_constant, mul_one]
    exact add_le_add_left (sub_le_self _ hx.1) _
  · filter_upwards [he (y, TimeWeight.constant T le_rfl zero_lt_one)] with u hu
    change R y u.toState + P.penalty S _ u.toState ≤ 1 at hu
    rw [hy, P.penalty_zero S u.finite] at hu
    linarith only [hu]
  filter_upwards [he (z, w)] with u hu
  change R z u.toState + P.penalty S w u.toState ≤ 1 at hu
  rw [hz, zero_mul, zero_add, P.penalty_eq S w u.finite] at hu
  have ha (x : ℝ) : w.a x = 1 := rfl
  have hw : w.tail 0 = 1 + T := by simp [w, TimeWeight.tail_constant]
  simp only [ha, mul_one, hw] at hu
  exact sub_le_iff_le_add.mp hu

theorem problem (h : Balance S P D R) : Problem D (constraint S P R) := by
  refine ⟨h.domain, fun y => (h.observable y.1).functional.add (P.penalty_functional S y.2),
    ?_, ?_, fun y => h.single y.1 y.2, h.control⟩
  · intro y z
    obtain ⟨t, ht⟩ := h.add y.1 z.1
    refine ⟨(t, y.2.add z.2), fun u => ?_⟩
    simp only [constraint, ht, P.penalty_add S _ _ u.finite]
    ring
  intro y c hc
  obtain ⟨t, ht⟩ := h.mul y.1 c
  refine ⟨(t, y.2.scale hc), fun u => ?_⟩
  simp only [constraint, ht, P.penalty_scale S _ hc u.finite, mul_add]

end Balance

end JabinWang.Existence
