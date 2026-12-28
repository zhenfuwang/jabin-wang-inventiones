import JabinWang.Theorem4Borel
import JabinWang.BorelProductLaw

/-!
# Equations (24) and (25) with product densities
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

open BorelRows

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {r : X → ℝ} {φ : X → X → ℝ} {N : ℕ}

/-- Theorem 4 in the notation of the paper, with an arbitrary base probability.
Both the cancellations and the conclusion use densities in the integrands.
The law in the smallness criterion is the measure with density `r`. -/
theorem theorem4_density (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hm : ∫ x, r x ∂μ = 1)
    (hφ : Measurable (uncurry φ))
    (hx : ∀ z, ∫ x, r x * φ x z ∂μ = 0) (hz : ∀ x, ∫ z, r z * φ x z ∂μ = 0)
    (hγ : gamma (lawOfDensity μ r) φ < 1) (hN : 0 < N) :
    let W := fun x : Fin N → X =>
      (∏ i, r (x i)) * Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, φ (x i) (x j))
    Integrable W (Measure.pi fun _ => μ) ∧
      (∫ x, W x ∂(Measure.pi fun _ => μ)) ≤ 2 / (1 - (gamma (lawOfDensity μ r) φ).toReal) := by
  letI := lawOfDensity_probability hr hm
  have hc : DoubleCentered (lawOfDensity μ r) φ :=
    ⟨fun z => (integral_density hr hm (fun x => φ x z)).trans (hx z),
      fun x => (integral_density hr hm (φ x)).trans (hz x)⟩
  have h := theorem4_borel hφ hc hγ hN
  dsimp only at h
  rw [← law_product N hr hm, integrable_density (nonneg_product N hr)
    (integral_productDensity N hm), integral_density (nonneg_product N hr)
      (integral_productDensity N hm)] at h
  exact h

/-- The flat torus, written in half-open coordinates as throughout the
particle equation. No pointwise choice of the density is prescribed. -/
theorem theorem4_torus {d : ℕ} {ρ : Cell d → ℝ} {ψ : Cell d → Cell d → ℝ}
    (hr : ∀ᵐ x ∂torusVolume d, 0 ≤ ρ x) (hm : ∫ x, ρ x ∂torusVolume d = 1)
    (hψ : Measurable (uncurry ψ))
    (hx : ∀ z, ∫ x, ρ x * ψ x z ∂torusVolume d = 0)
    (hz : ∀ x, ∫ z, ρ z * ψ x z ∂torusVolume d = 0)
    (hγ : gamma (lawOfDensity (torusVolume d) ρ) ψ < 1) (hN : 0 < N) :
    let W := fun x : Fin N → Cell d =>
      (∏ i, ρ (x i)) * Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, ψ (x i) (x j))
    Integrable W (Measure.pi fun _ => torusVolume d) ∧
      (∫ x, W x ∂(Measure.pi fun _ => torusVolume d)) ≤
        2 / (1 - (gamma (lawOfDensity (torusVolume d) ρ) ψ).toReal) :=
  theorem4_density hr hm hψ hx hz hγ hN

end JabinWang
