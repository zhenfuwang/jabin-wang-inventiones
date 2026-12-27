import Checks.Parity
import JabinWang.SignCritical
import JabinWang.SignSubcritical

/-!
# The exact bounded threshold on the two-dimensional torus
-/

namespace JabinWang
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

variable {b : ℝ}

namespace Checks.Parity

theorem fair : FairSign (torusVolume 2) spin :=
  ⟨spin_measurable,spin_sq,spin_centered⟩

/-- At the critical coefficient the minimum is still zero but the
partition functions are unbounded. The discontinuous kernel is centered
in both coordinates and has constant absolute value. -/
theorem critical :
    let μ := torusVolume 2
    let K := rankInteraction (1 / 2) spin
    Measurable (Function.uncurry K) ∧ DoubleCentered μ K ∧
    (∀ x y, |K x y| = 1 / 2) ∧ deviationInfimum μ K = 0 ∧
    (∀ N : ℕ, 0 < N → exp (-1) * (2 * √(√(N : ℝ))) ≤ √π * partitionFunction μ K N) ∧
    Tendsto (partitionFunction μ K) atTop atTop := by
  intro μ K
  exact ⟨fair.rank_measurable (1 / 2),fair.rank_centered (1 / 2),
    fun x y => (fair.rank_abs (1 / 2) x y).trans (abs_of_nonneg (by norm_num)),
    (fair.zero_minimum_iff (b := 1 / 2) (by norm_num)).mpr le_rfl,fun _ hn => fair.critical_lower hn,
    fair.partition_unbounded (b := 1 / 2) le_rfl⟩

theorem sign_transition (hb : 0 ≤ b) :
    let μ := torusVolume 2
    let K := rankInteraction b spin
    (deviationInfimum μ K = 0 ↔ b ≤ 1 / 2) ∧
    (b < 1 / 2 → Tendsto (partitionFunction μ K) atTop (𝓝 (1 / √(1 - 2 * b)))) ∧
    (1 / 2 ≤ b → Tendsto (partitionFunction μ K) atTop atTop) :=
  ⟨fair.zero_minimum_iff hb,fair.partition_subcritical hb,fair.partition_unbounded⟩

end Checks.Parity

end JabinWang
