import JabinWang.FunctionKernel
import JabinWang.KernelDrift

/-!
# Off-diagonal particle interactions

Check the deletion of the diagonal at each scale, the normalization by
the full particle count, and the action of the zero distribution.
-/

namespace JabinWang.Checks
open MeasureTheory Filter
open scoped Topology

variable {d N : ℕ} {ι : Type*}

/-- There are no pairs for a single particle, for any kernel and weight. -/
theorem one_particle_action (μ : Measure (ℝ × (Fin 1 → Cell d)))
    (κ : CellAction d ι) (a : ι) (i : Fin 1) (b : ℝ × (Fin 1 → Cell d) → ℝ) :
    particleAction μ κ a i b = 0 := by
  have he : Finset.univ.erase i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  unfold particleAction
  simp only [pairRow, he, Finset.sum_empty, zero_div]
  exact tendsto_const_nhds.limUnder_eq

/-- The ordinary pair sum for a constant kernel of value one has
weight (N - 1) / N. In particular the diagonal value need not vanish. -/
theorem constant_particle_action (μ : Measure (ℝ × (Fin N → Cell d)))
    [IsProbabilityMeasure μ] (hac : RelativeAC μ) (i : Fin N) :
    particleAction μ (fun (_ : Unit) φ => ∫ x, φ x ∂torusVolume d) () i (fun _ => 1) =
      ((N - 1 : ℕ) : ℝ) / N := by
  rw [particleAction_of_function (k := fun _ => 1) (K := 1)
    (by intro φ _; simp) measurable_const (fun _ _ => rfl) (by simp) hac i (integrable_const _)]
  simp [pairRow, Finset.card_erase_of_mem]

/-- A zero interaction contributes nothing to the entropy production. -/
theorem zero_particle_divergence (μ : Measure (ℝ × (Fin N → Cell d))) :
    kernelParticleDivergence μ 0 = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold particleAction
  simp only [pairRow, regularizedAction, kernelDiv, Pi.zero_apply, Finset.sum_const_zero,
    neg_zero, mul_zero, integral_zero, zero_div]
  exact tendsto_const_nhds.limUnder_eq

end JabinWang.Checks
