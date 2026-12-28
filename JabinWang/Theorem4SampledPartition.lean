import JabinWang.SampledPartition

/-!
# Section 2.2 and both moment ranges under almost everywhere cancellation
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

open SampledRows

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {φ : X → X → ℝ}
  (hp : AEMeasurable (uncurry φ) (μ.prod μ)) (hd : AEMeasurable (fun x => φ x x) μ)
  (hc : Centered μ φ) (hγ : gamma μ φ < 1)

include hp hd hc

/-- Both estimates with the minimum rate. No smallness is needed. -/
theorem propositions4_5_ae {N : ℕ} (hf : rate μ φ < ⊤) (hN : 0 < N) (k : ℕ) :
    let M := (∫ x : Fin N → X, meanInteraction φ x ^ (2 * k) ∂(Measure.pi fun _ => μ)) /
      (2 * k).factorial
    M ≤ (6 * Real.exp 1 ^ 2 * (rate μ φ).toReal) ^ (2 * k) ∧
      M ≤ (1600 * (rate μ φ).toReal) ^ (2 * k) := by
  obtain ⟨ψ, hm, hψ, he, _, hr, _⟩ := minimum hp hd hc
  have h : (fun x : Fin N → X => meanInteraction φ x ^ (2 * k)) =ᵐ[Measure.pi fun _ => μ]
      (fun x => meanInteraction ψ x ^ (2 * k)) := by
    filter_upwards [he.table N] with x hx
    simp only [meanInteraction, pairSum, hx]
  rw [integral_congr_ae h, ← hr]
  exact propositions4_5_borel hm hψ (hr.trans_lt hf) hN k

include hγ

theorem theorem4_empirical_ae {N : ℕ} (hN : 0 < N) :
    partitionFunction μ φ N ≤ 2 / (1 - (gamma μ φ).toReal) := by
  obtain ⟨ψ, hm, hψ, he, _, _, hg⟩ := minimum hp hd hc
  rw [he.partition hN, ← hg]
  exact theorem4_empirical_borel hm hψ (hg.trans_lt hγ) hN

theorem theorem4_deviation_ae :
    deviationInfimum μ φ = 0 ∧
    ∀ ν : Measure X, IsProbabilityMeasure ν → (deviationFunctional μ φ ν = 0 ↔ ν = μ) := by
  obtain ⟨ψ, hm, hψ, he, _, _, hg⟩ := minimum hp hd hc
  obtain ⟨h, h'⟩ := theorem4_deviation_borel hm hψ (hg.trans_lt hγ)
  refine ⟨he.infimum.trans h, fun ν hν => ?_⟩
  rw [he.cost ν]
  exact h' ν hν

theorem theorem4_partition_limit_ae :
    let r := 4 * Real.exp 1 ^ 2 * (rate μ φ).toReal
    Tendsto (partitionFunction μ φ) atTop (𝓝 (partitionLimit μ φ)) ∧
    Real.exp (∫ x, φ x x ∂μ) ≤ partitionLimit μ φ ∧
    partitionLimit μ φ ≤ 2 / (1 - (gamma μ φ).toReal) ∧
    HasSum (fun p : ℕ => (∑ w ∈ pairedWords p, wordIntegral μ φ w) / (p.factorial : ℝ) ^ 2)
      (partitionLimit μ φ) ∧
    Summable (fun p => |partitionCoefficient μ φ p|) ∧
    ∀ N, 0 < N → |partitionFunction μ φ N - partitionLimit μ φ| ≤ partitionRate r / N := by
  obtain ⟨ψ, hm, hψ, he, _, hr, hg⟩ := minimum hp hd hc
  obtain ⟨ht,hl,hu,hp',hs,hb⟩ := theorem4_partition_limit_borel hm hψ (hg.trans_lt hγ)
  have hdiag : (fun x => φ x x) =ᵐ[μ] (fun x => ψ x x) := he.self
  rw [he.limit, integral_congr_ae hdiag, ← hr, ← hg]
  simp only [he.word, he.coefficient]
  refine ⟨ht.congr' ?_, hl, hu, hp', hs, fun N hN => ?_⟩
  · exact (eventually_gt_atTop 0).mono fun _ hN => (he.partition hN).symm
  · rw [he.partition hN]
    exact hb N hN

end JabinWang
