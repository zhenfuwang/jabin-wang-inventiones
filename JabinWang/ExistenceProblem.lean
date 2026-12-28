import JabinWang.ExistenceSeparation
import JabinWang.ExistenceFunctional
import JabinWang.ExistenceLimit

/-!
# Solving all constraints by separation and weak compactness
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J Y : Type*} {D : State μ J → Prop}

/-- The linear side conditions, such as the distributional gradient
identity, are imposed throughout the approximation. -/
structure Domain (D : State μ J → Prop) : Prop where
  mix : ∀ u v : Trial μ J, D u.toState → D v.toState →
    ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a + b = 1 →
      D (u.toState.mix v.toState ha hb)
  closed : ∀ {l : Filter (Trial μ J)} [l.NeBot] {q : State μ J},
    Converges μ l Trial.toState q → (∀ᶠ u in l, D u.toState) → D q

theorem Observable.zero {F : State μ J → ℝ} (h : Observable F) :
    Domain (fun q => F q = 0) := by
  constructor
  · intro u v hu hv a b ha hb he
    rw [h.mix u v ha hb he, hu, hv, mul_zero, mul_zero, zero_add]
  intro l hl q hc he
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto hc) tendsto_const_nhds he

theorem Domain.all {A : ι → State μ J → Prop} (h : ∀ i, Domain (A i)) :
    Domain (fun q => ∀ i, A i q) := by
  constructor
  · intro u v hu hv a b ha hb he i
    exact (h i).mix u v (hu i) (hv i) ha hb he
  intro l hl q hc he i
  exact (h i).closed hc (he.mono fun _ hx => hx i)

structure Problem (D : State μ J → Prop) (C : Y → State μ J → ℝ) : Prop where
  domain : Domain D
  functional : ∀ y, Functional (C y)
  add : ∀ y z, ∃ t, ∀ u : Trial μ J, C t u.toState = C y u.toState + C z u.toState
  scale : ∀ y a, 0 < a → ∃ t, ∀ u : Trial μ J, C t u.toState = a * C y u.toState
  single : ∀ y, ∃ u : Trial μ J, D u.toState ∧ C y u.toState ≤ 0
  control : ∀ l : Filter (Trial μ J), (∀ y, ∀ᶠ u in l, C y u.toState ≤ 1) →
    ∃ B, Control l id B

namespace Problem
variable {C : Y → State μ J → ℝ}

theorem separation (h : Problem D C) :
    Separation (fun (u : {u : Trial μ J // D u.toState}) y => C y u.val.toState) := by
  constructor
  · intro u v a b ha hb he
    exact ⟨⟨u.val.mix v.val ha hb he,
      h.domain.mix u.val v.val u.property v.property ha hb he⟩,
      fun y => (h.functional y).mix u.val v.val ha hb he⟩
  · intro y z
    obtain ⟨t, ht⟩ := h.add y z
    exact ⟨t, fun u => ht u.val⟩
  · intro y a ha
    obtain ⟨t, ht⟩ := h.scale y a ha
    exact ⟨t, fun u => ht u.val⟩
  intro y
  obtain ⟨u, hu, hh⟩ := h.single y
  exact ⟨⟨u, hu⟩, hh⟩

/-- Keep the approximating trials as well as the exact limit. This lets
different problems share a single compactness argument. -/
theorem approach [IsFiniteMeasure μ] [Nonempty Y] (h : Problem D C) :
    ∃ (q : State μ J) (V : Ultrafilter (Trial μ J)),
      q.FiniteCost ∧ D q ∧ (∀ y, C y q ≤ 0) ∧
      Converges μ V Trial.toState q ∧ (∀ᶠ u in (V : Filter (Trial μ J)), D u.toState) ∧
      ∀ y ε, 0 < ε → ∀ᶠ u in (V : Filter (Trial μ J)), C y u.toState ≤ ε := by
  let X := {u : Trial μ J // D u.toState}
  haveI : Nonempty X := by
    obtain ⟨u,hu,_⟩ := h.single (Classical.arbitrary Y)
    exact ⟨u,hu⟩
  obtain ⟨U, hu⟩ := h.separation.simultaneous
  let V := U.map (fun u : X => u.val)
  obtain ⟨B, hb⟩ := h.control (V : Filter (Trial μ J)) (fun y => hu y 1 zero_lt_one)
  obtain ⟨q, hf, hc⟩ := Control.limit (U := V) hb
  have hd : ∀ᶠ u in (V : Filter (Trial μ J)), D u.toState := by
    change ∀ᶠ u in (U : Filter X), D u.val.toState
    exact Eventually.of_forall (fun u => u.property)
  exact ⟨q, V, hf, h.domain.closed hc hd, (fun y =>
    ((h.functional y).lower hc).nonpos (hu y)), hc, hd, hu⟩

theorem solve [IsFiniteMeasure μ] [Nonempty Y] (h : Problem D C) :
    ∃ q : State μ J, q.FiniteCost ∧ D q ∧ ∀ y, C y q ≤ 0 := by
  obtain ⟨q,_,hf,hd,hy,_⟩ := h.approach
  exact ⟨q,hf,hd,hy⟩

end Problem

end JabinWang.Existence
