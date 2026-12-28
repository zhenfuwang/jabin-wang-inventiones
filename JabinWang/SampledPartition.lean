import JabinWang.EmpiricalEntries
import JabinWang.BorelPartition
import JabinWang.Theorem4AE

/-!
# Invariance of the partition and deviation formulas under both sampling laws
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace SampledRows

open InformationTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
  {φ ψ : X → X → ℝ} {N p : ℕ}

namespace Agreement

variable (h : Agreement μ φ ψ)
include h

theorem table (N : ℕ) :
    ∀ᵐ x : Fin N → X ∂Measure.pi (fun _ => μ),
      ∀ i j, φ (x i) (x j) = ψ (x i) (x j) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : j = i
  · subst j
    exact (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae h.self
  · exact (measurePreserving_pair μ he).quasiMeasurePreserving.ae h.pair

theorem word (w : PairWord N p) : wordIntegral μ φ w = wordIntegral μ ψ w := by
  apply integral_congr_ae
  filter_upwards [h.table N] with x hx
  simp only [pairProduct, hx]

theorem coefficient (p : ℕ) : partitionCoefficient μ φ p = partitionCoefficient μ ψ p := by
  simp only [partitionCoefficient_formula, h.word]

theorem limit : partitionLimit μ φ = partitionLimit μ ψ := by
  simp only [partitionLimit, h.coefficient]

theorem partition [MeasurableSingletonClass X] (hN : 0 < N) :
    partitionFunction μ φ N = partitionFunction μ ψ N := by
  apply integral_congr_ae
  filter_upwards [h.table N] with x hx
  rw [empirical_pair_eq_any hN x φ, empirical_pair_eq_any hN x ψ]
  simp only [meanInteraction, pairSum, hx]

/-- An infinite relative entropy costs infinity for both representatives.
Every finite-cost comparison law is absolutely continuous. -/
theorem cost (ν : Measure X) [IsProbabilityMeasure ν] :
    deviationFunctional μ φ ν = deviationFunctional μ ψ ν := by
  by_cases hD : klDiv ν μ = ⊤
  · rw [deviationFunctional_infinite hD, deviationFunctional_infinite hD]
  have ha := (klDiv_ne_top_iff.mp hD).1
  have he : populationInteraction ν φ = populationInteraction ν ψ :=
    integral_congr_ae ((ha.prod ha).ae_le h.pair)
  rw [deviationFunctional, deviationFunctional, he]

theorem infimum : deviationInfimum μ φ = deviationInfimum μ ψ := by
  unfold deviationInfimum
  refine iInf_congr fun ν => iInf_congr fun hν => ?_
  exact h.cost ν

end Agreement

end SampledRows

end JabinWang
