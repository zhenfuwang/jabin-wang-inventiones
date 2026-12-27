import Checks.Empirical
import JabinWang.PartitionLimit
import JabinWang.TorusSlope

/-!
# The new limit formula evaluated on diagonal interactions
-/

namespace JabinWang
open Real MeasureTheory Finset Filter
open scoped ENNReal Topology


namespace Checks.Empirical

theorem diagonal_limit (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    {a : ℝ} (hs : 4 * exp 1 ^ 2 * |a| < 1) :
    partitionLimit ν (diagonal a) = exp a ∧
    HasSum (fun p : ℕ => (∑ w ∈ pairedWords p, wordIntegral ν (diagonal a) w) /
      (p.factorial : ℝ) ^ 2) (exp a) := by
  have hg := fun _ : ℝ => abs_nonneg a
  have hb : ∀ᵐ x ∂ν, ∀ y, |diagonal a x y| ≤ |a| := by
    filter_upwards with x y
    by_cases he : x = y
    · simp [diagonal,he]
    · simp [diagonal,he]
  have hlp : LpGrowth ν (fun _ => |a|) |a| :=
    LpGrowth.of_bound measurable_const (abs_nonneg _) fun _ => (abs_abs a).le
  have ht := partitionFunction_tendsto (diagonal_measurable a) (diagonal_centered ν a)
    hg hb hlp (abs_nonneg _) hs
  have hu : Tendsto (partitionFunction ν (diagonal a)) atTop (𝓝 (exp a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using (diagonal_partition ν a hN).2.symm
  have he := tendsto_nhds_unique ht hu
  refine ⟨he,?_⟩
  rw [← he]
  exact partitionLimit_pairings (diagonal_measurable a) (diagonal_centered ν a)
    hg hb hlp (abs_nonneg _) hs

end Checks.Empirical

end JabinWang
