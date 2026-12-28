import JabinWang.Theorem4Borel
import JabinWang.PartitionLimit
import JabinWang.Deviation

/-!
# Measurable kernels in the large deviation formulation of Section 2.2
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

open BorelRows

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {φ : X → X → ℝ}
  (hφ : Measurable (uncurry φ)) (hc : DoubleCentered μ φ) (hγ : gamma μ φ < 1)

include hφ hc hγ

/-- Uniform bound in the empirical-measure formulation. -/
theorem theorem4_empirical_borel {N : ℕ} (hN : 0 < N) :
    partitionFunction μ φ N ≤ 2 / (1 - (gamma μ φ).toReal) := by
  obtain ⟨hb, hm, he, hf, hs⟩ := row_data hφ hγ
  rw [gamma_real, he]
  exact theorem4_empirical hφ hc hb hm hf hs hN

/-- Vanishing infimum and the unique minimizing law. -/
theorem theorem4_deviation_borel :
    deviationInfimum μ φ = 0 ∧
    ∀ ν : Measure X, IsProbabilityMeasure ν → (deviationFunctional μ φ ν = 0 ↔ ν = μ) := by
  obtain ⟨hb, hm, _, hf, hs⟩ := row_data hφ hγ
  exact theorem4_deviation hφ hc hb hm hf hs

/-- Convergence, both bounds, the pairing formula and the finite-size error
all hold with the single extended smallness hypothesis of Theorem 4. -/
theorem theorem4_partition_limit_borel :
    let r := 4 * Real.exp 1 ^ 2 * (rate μ φ).toReal
    Tendsto (partitionFunction μ φ) atTop (𝓝 (partitionLimit μ φ)) ∧
    Real.exp (∫ x, φ x x ∂μ) ≤ partitionLimit μ φ ∧
    partitionLimit μ φ ≤ 2 / (1 - (gamma μ φ).toReal) ∧
    HasSum (fun p : ℕ => (∑ w ∈ pairedWords p, wordIntegral μ φ w) / (p.factorial : ℝ) ^ 2)
      (partitionLimit μ φ) ∧
    Summable (fun p => |partitionCoefficient μ φ p|) ∧
    ∀ N, 0 < N → |partitionFunction μ φ N - partitionLimit μ φ| ≤ partitionRate r / N := by
  obtain ⟨hb, hm, he, hf, hs⟩ := row_data hφ hγ
  rw [gamma_real, he]
  exact theorem4_partition_limit hφ hc hb hm hf hs

end JabinWang
