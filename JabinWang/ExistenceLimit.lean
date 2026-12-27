import JabinWang.ExistenceVacuum
import JabinWang.ExistenceEntropyLimit
import JabinWang.ExistenceActionLimit

/-!
# Compactness for densities with finite integrated costs
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J : Type*} {U : Ultrafilter ι} {u : ι → Trial μ J} {B : ℝ}

theorem Control.finite (h : Control U u B) {q : State μ J}
    (hc : Converges μ U (fun i => (u i).toState) q) : q.FiniteCost := by
  refine ⟨?_, fun j => ?_, h.vacuum hc⟩
  · have he := entropy_minorants hc Weight.one
    simp only [mul_one] at he
    exact (he.bound h.entropy).1
  have hi := action_minorants hc Weight.one j
  simp only [mul_one] at hi
  exact (hi.bound (h.action j)).1

theorem Control.limit (h : Control U u B) :
    ∃ q : State μ J, q.FiniteCost ∧ Converges μ U (fun i => (u i).toState) q := by
  obtain ⟨q, hc⟩ := h.compact
  exact ⟨q, h.finite hc, hc⟩

end JabinWang.Existence
