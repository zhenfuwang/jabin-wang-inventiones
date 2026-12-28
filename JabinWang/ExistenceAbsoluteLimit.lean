import JabinWang.ExistenceProjectedPair
import JabinWang.EntropyDual

/-!
# Passing unbounded absolute moments to a population limit
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

/-- Uniform first moments survive convergence against bounded tests.
Measurability suffices since the tests used to define the limit are
not restricted to continuous functions. -/
theorem PopulationLimit.absolute (h : PopulationLimit U q v) (hg : Measurable g)
    (hb : ∀ i, Integrable g (law (q i) T) ∧ (∫ z, ‖g z‖ ∂law (q i) T) ≤ K) :
    Integrable g (law v T) ∧ (∫ z, ‖g z‖ ∂law v T) ≤ K := by
  let u := truncate (fun z => ‖g z‖)
  have hi (w : Population N d T) (n : ℕ) : Integrable (u n) (law w T) :=
    integrable_law_top w le_rfl (truncate_top hg.norm n _)
  have hn (n) : 0 ≤ᵐ[law v T] u n := by
    refine ae_of_all _ fun z => ?_
    change 0 ≤ u n z
    unfold u truncate
    split <;> simp
  have ht (z) : Tendsto (fun n => u n z) atTop (𝓝 ‖g z‖) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ‖‖g z‖‖)] with n hzn
    simp only [u,truncate,if_pos hzn]
  have hs (n) : (∫ z, u n z ∂law v T) ≤ K := by
    refine le_of_tendsto (h.integral (truncate_top hg.norm n _))
      (Eventually.of_forall fun i => le_trans ?_ (hb i).2)
    apply integral_mono (hi _ _) (hb i).1.norm
    intro z
    change u n z ≤ ‖g z‖
    unfold u truncate
    split <;> simp
  obtain ⟨hi',hs'⟩ := fatou_bound (hi v) hn hg.norm (ae_of_all _ ht) hs
  exact ⟨(integrable_norm_iff hg.aestronglyMeasurable).mp hi',hs'⟩

end Existence

end

end JabinWang
