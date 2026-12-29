import JabinWang.JFA.ActionCompact

/-!
# Returning signed currents to the original volume

The quadratic perspective is homogeneous of degree one. Thus a change
of reference preserves the local action exactly, including at zero.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} (G : Weighting m)

namespace Weighting

def scaleState (u : State m J) : State G.base J where
  p := G.scale u.p
  w j := G.scale (u.w j)
  nonneg y := div_nonneg (u.nonneg y) (G.positive y).le
  measurable := G.scale_measurable u.measurable
  field j := G.scale_measurable (u.field j)
  mass := (G.integrable_scale _).mpr u.mass
  current j := (G.integrable_scale _).mpr (u.current j)

def restoreState (u : State G.base J) : State m J where
  p := G.restore u.p
  w j := G.restore (u.w j)
  nonneg y := mul_nonneg (G.positive y).le (u.nonneg y)
  measurable := G.restore_measurable u.measurable
  field j := G.restore_measurable (u.field j)
  mass := (G.integrable _).mp u.mass
  current j := (G.integrable _).mp (u.current j)

theorem state_cost (u : State m J) (j : J) :
    G.restore ((G.scaleState u).I j) = u.I j := G.action_scale _ _

theorem state_action (u : State m J) (j : J) :
    Integrable ((G.scaleState u).I j) G.base ↔ Integrable (u.I j) m := by
  rw [G.integrable,G.state_cost]

theorem state_vacuum (u : State m J) (j : J) :
    (∀ᵐ y ∂G.base, (G.scaleState u).p y = 0 → (G.scaleState u).w j y = 0) ↔
      ∀ᵐ y ∂m, u.p y = 0 → u.w j y = 0 := by
  rw [G.ae_eq]
  simp only [scaleState,scale,div_eq_zero_iff,(G.positive _).ne',or_false]

theorem integral_cost (u : State m J) (j : J) :
    (∫ y, (G.scaleState u).I j y ∂G.base) = ∫ y, u.I j y ∂m := by
  rw [G.integral,G.state_cost]

theorem local_cost (u : State m J) (j : J) {S : Set Y} (hS : MeasurableSet S) :
    (∫ y in S, (G.scaleState u).I j y ∂G.base) = ∫ y in S, u.I j y ∂m := by
  rw [← integral_indicator hS,← integral_indicator hS,G.integral,← G.state_cost u j]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by by_cases hy : y ∈ S <;> simp [restore,hy]

theorem scale_restoreState (u : State G.base J) : G.scaleState (G.restoreState u) = u := by
  cases u
  simp [scaleState,restoreState]

theorem restore_limit {u : ℕ → State m J} {q : State G.base J}
    (hl : ActionLimit (fun n => G.scaleState (u n)) q) :
    ActionLimit u (G.restoreState q) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · simpa only [scaleState,restoreState,restore_scale] using G.weak_restore hl.weak.density
  · intro j
    simpa only [scaleState,restoreState,restore_scale] using G.weak_restore (hl.weak.field j)
  · intro j
    rw [← G.state_action,G.scale_restoreState]
    exact hl.integrable j
  · intro j
    rw [← G.state_vacuum,G.scale_restoreState]
    exact hl.vacuum j
  · intro j S hS
    have h := hl.lower j S hS
    simp only [G.local_cost _ j hS] at h
    rw [← G.local_cost (G.restoreState q) j hS,G.scale_restoreState]
    exact h

end Weighting

end
end JabinWang.JFA.Split
