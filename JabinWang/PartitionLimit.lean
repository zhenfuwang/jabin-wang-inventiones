import JabinWang.PartitionRate
import JabinWang.PairedWords
import JabinWang.PartitionLower

/-!
# The partition limit in Section 2.2 under the hypotheses of Theorem 4
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem partitionLimit_pairings (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1) :
    HasSum (fun p : ℕ => (∑ w ∈ pairedWords p, wordIntegral μ K w) / (p.factorial : ℝ) ^ 2)
      (partitionLimit μ K) := by
  simp_rw [← partitionCoefficient_pairings hK hc hg hb hlp]
  exact partitionLimit_hasSum hK hc hg hb hlp hB hsmall

theorem partitionFunction_tendsto (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1) :
    Tendsto (partitionFunction μ K) atTop (𝓝 (partitionLimit μ K)) := by
  let C := partitionRate (4 * Real.exp 1 ^ 2 * B)
  have ht : Tendsto (fun N : ℕ => C / N) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.dist_eq]
  exact partitionFunction_rate hK hc hg hb hlp hB hsmall hN

theorem partitionLimit_lower (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1) :
    Real.exp (∫ x, K x x ∂μ) ≤ partitionLimit μ K := by
  refine ge_of_tendsto (partitionFunction_tendsto hK hc hg hb hlp hB hsmall) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
    using partitionFunction_lower hK hc hg hb hlp hB hsmall hN

omit hg hb hlp in
/-- A consequence of the hypotheses of Theorem 4 for equation (27).
No continuity of the kernel is used. -/
theorem theorem4_partition_limit
    (hrows : ∀ᵐ x ∂μ, BddAbove (Set.range fun z => |K x z|))
    (hm : AEStronglyMeasurable (rowSup K) μ) (hfin : lpRate μ (rowSup K) < ⊤)
    (hs : theorem4Gamma (lpRate μ (rowSup K)).toReal < 1) :
    let r := 4 * Real.exp 1 ^ 2 * (lpRate μ (rowSup K)).toReal
    Tendsto (partitionFunction μ K) atTop (𝓝 (partitionLimit μ K)) ∧
    Real.exp (∫ x, K x x ∂μ) ≤ partitionLimit μ K ∧
    partitionLimit μ K ≤ 2 / (1 - theorem4Gamma (lpRate μ (rowSup K)).toReal) ∧
    HasSum (fun p : ℕ => (∑ w ∈ pairedWords p, wordIntegral μ K w) / (p.factorial : ℝ) ^ 2)
      (partitionLimit μ K) ∧
    Summable (fun p => |partitionCoefficient μ K p|) ∧
    ∀ N, 0 < N → |partitionFunction μ K N - partitionLimit μ K| ≤ partitionRate r / N := by
  intro r
  have hpos (x : X) : 0 ≤ rowSup K x := Real.iSup_nonneg fun _ => abs_nonneg _
  have hen : ∀ᵐ x ∂μ, ∀ z, |K x z| ≤ rowSup K x :=
    hrows.mono fun _ hx z => le_ciSup hx z
  have hLp := lpGrowth_of_rate hm hfin
  have hr : r < 1 := by
    have h : r ^ 2 < 1 := (theorem4Gamma_dominates _).trans_lt hs
    nlinarith
  have ht := partitionFunction_tendsto hK hc hpos hen hLp ENNReal.toReal_nonneg hr
  refine ⟨ht,partitionLimit_lower hK hc hpos hen hLp ENNReal.toReal_nonneg hr,?_,
    partitionLimit_pairings hK hc hpos hen hLp ENNReal.toReal_nonneg hr,
    partitionLimit_summable hK hc hpos hen hLp ENNReal.toReal_nonneg hr,
    fun _ hN => partitionFunction_rate hK hc hpos hen hLp ENNReal.toReal_nonneg hr hN⟩
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
    using theorem4_empirical hK hc hrows hm hfin hs hN

end JabinWang
