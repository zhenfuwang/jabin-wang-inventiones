import JabinWang.ExistenceBalance

/-!
# Separating the weak equation from the entropy constraints
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J Y : Type*} [Fintype J] {T S : ℝ}
  {D : State (slab μ T) J → Prop} {P : Production (slab μ T) J}
  {R : Y → State (slab μ T) J → ℝ}

theorem remove_shift {A B : ℝ} (h : ∀ b : ℝ, 0 < b → A + b * B ≤ 0) : A ≤ 0 := by
  have hx : Tendsto (fun b => A + b * B) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
      (a := 0))).mul_const B).const_add A
  apply le_of_tendsto hx
  filter_upwards [self_mem_nhdsWithin] with b hb using h b hb

namespace Balance

theorem approach (h : Balance S P D R) :
    ∃ (q : State (slab μ T) J) (V : Ultrafilter (Trial (slab μ T) J)),
      q.FiniteCost ∧ D q ∧ (∀ y, R y q = 0) ∧
      (∀ w : TimeWeight T, P.penalty S w q ≤ 0) ∧
      Converges (slab μ T) V Trial.toState q ∧ (∀ᶠ u in (V : Filter (Trial (slab μ T) J)), D u.toState) ∧
      ∀ y w ε, 0 < ε → ∀ᶠ u in (V : Filter (Trial (slab μ T) J)),
        R y u.toState + P.penalty S w u.toState ≤ ε := by
  obtain ⟨y₀, hy₀⟩ := h.mass 0
  haveI : Nonempty (Y × TimeWeight T) :=
    ⟨(y₀, TimeWeight.constant T le_rfl zero_lt_one)⟩
  obtain ⟨q,V,hq,hd,hc,hv,ha,he⟩ := h.problem.approach
  have hn (y : Y) : R y q ≤ 0 := by
    apply remove_shift (B := (∫ z, P.value q z ∂slab μ T) - S)
    intro b hb
    rw [← P.penalty_zero S hq hb]
    exact hc (y, TimeWeight.constant T le_rfl hb)
  refine ⟨q,V,hq,hd,(fun y => le_antisymm (hn y) ?_),(fun w => ?_),hv,ha,fun y w => he (y,w)⟩
  · obtain ⟨t, ht⟩ := h.mul y (-1)
    have hh := hn t
    rw [ht, neg_one_mul] at hh
    exact neg_nonpos.mp hh
  have hh : R y₀ q + P.penalty S w q ≤ 0 := hc (y₀,w)
  rwa [hy₀, zero_mul, zero_add] at hh

theorem solve (h : Balance S P D R) :
    ∃ q : State (slab μ T) J, q.FiniteCost ∧ D q ∧ (∀ y, R y q = 0) ∧
      ∀ w : TimeWeight T, P.penalty S w q ≤ 0 := by
  obtain ⟨q,_,hf,hd,hr,hp,_⟩ := h.approach
  exact ⟨q,hf,hd,hr,hp⟩

end Balance

end JabinWang.Existence
