import JabinWang.TiltedEnvelope
import JabinWang.TiltedPairs
import JabinWang.PairEntropy

/-!
# The interaction of a comparison law with itself is controlled by entropy
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

variable (hB : 0 ≤ B)
include hB

omit hc in
theorem populationInteraction_finite (hD : klDiv ν μ ≠ ∞) :
    Integrable (Function.uncurry K) (ν.prod ν) :=
  populationInteraction_integrable hK (hlp.integrable_of_finiteKL hg hB hD)
    ((klDiv_ne_top_iff.mp hD).1.ae_le hb)

/-- Use the exact entropy per particle of a product law. The only finite
size correction in the expectation comes from coincident labels. -/
theorem populationInteraction_finite_sample (hD : klDiv ν μ ≠ ∞) (hN : 0 < N) :
    |populationInteraction ν K + (meanDiagonal ν K - populationInteraction ν K) / N| ≤
      8 * Real.exp 1 ^ 2 * B * ((klDiv ν μ).toReal + 2 / N) := by
  obtain ⟨p,hm,hp,hf,he,hkl⟩ := finiteKL_density hD
  obtain ⟨hprod,hent⟩ := hf.iid hp hm hN
  have hu := abs_pairAverage_le_of_growth hprod hN hK hc hg hb hlp hB
  rw [hent,hkl,pairAverage,← integral_product_test hp hm hf.mass] at hu
  change |(∫ x : Fin N → X, meanInteraction K x ∂Measure.pi fun _ => lawOfDensity μ p) /
    N| ≤ _ at hu
  rwa [he,iid_interaction_eq hK (hlp.integrable_of_finiteKL hg hB hD)
    ((klDiv_ne_top_iff.mp hD).1.ae_le hb) hN] at hu

/-- A bound for arbitrary comparison laws of finite entropy. Smallness
of the kernel is only needed later to conclude strict minimality. -/
theorem abs_populationInteraction_le (hD : klDiv ν μ ≠ ∞) :
    |populationInteraction ν K| ≤ 8 * Real.exp 1 ^ 2 * B * (klDiv ν μ).toReal := by
  have ht (C : ℝ) : Tendsto (fun N : ℕ => C / N) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  have ha := ((ht (meanDiagonal ν K - populationInteraction ν K)).const_add
    (populationInteraction ν K)).abs
  have hb' := ((ht 2).const_add (klDiv ν μ).toReal).const_mul (8 * Real.exp 1 ^ 2 * B)
  rw [add_zero] at ha hb'
  refine le_of_tendsto_of_tendsto ha hb' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
    using populationInteraction_finite_sample hK hc hg hb hlp hB hD hN

end JabinWang
