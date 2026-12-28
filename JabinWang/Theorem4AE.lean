import JabinWang.SampledMinimum
import JabinWang.EmpiricalDiagonal

/-!
# Theorem 4 for kernels specified up to both sampling laws
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

open SampledRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ ψ : X → X → ℝ} {N : ℕ}

/-- Agreement for the two laws suffices to identify the whole exponent. -/
theorem SampledRows.Agreement.exponential (h : Agreement μ φ ψ) (hN : 0 < N) :
    (fun x : Fin N → X => Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, φ (x i) (x j)))
      =ᵐ[Measure.pi fun _ => μ]
    (fun x : Fin N → X => Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, ψ (x i) (x j))) := by
  have hd : ∀ᵐ x ∂μ, φ x x = ψ x x + 0 := h.self.mono fun _ hx => by rw [add_zero, hx]
  filter_upwards [meanInteraction_diagonal_shift hN h.pair hd] with x hx
  simpa only [meanInteraction, pairSum, add_zero, div_eq_inv_mul, mul_one] using
    congrArg Real.exp hx

variable [StandardBorelSpace X] (hp : AEMeasurable (uncurry φ) (μ.prod μ))
  (hd : AEMeasurable (fun x => φ x x) μ) (hc : Centered μ φ)

include hp hd hc

/-- The intrinsic version of (25). It only sees the essential supremum
over the second argument and the actual diagonal. Both cancellations
can hold almost everywhere, independently of one another. -/
theorem theorem4_ae (hγ : gamma μ φ < 1) (hN : 0 < N) :
    let W := fun x : Fin N → X => Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, φ (x i) (x j))
    Integrable W (Measure.pi fun _ => μ) ∧
      (∫ x, W x ∂(Measure.pi fun _ => μ)) ≤ 2 / (1 - (gamma μ φ).toReal) := by
  obtain ⟨ψ, hm, hψ, he, _, _, hg⟩ := minimum hp hd hc
  have h := theorem4_borel hm hψ (hg.trans_lt hγ) hN
  have hw := he.exponential hN
  exact ⟨h.1.congr hw.symm, (integral_congr_ae hw).trans_le (hg ▸ h.2)⟩

/-- The larger pointwise supremum of the article also suffices, without
assuming joint Borel measurability of the displayed representative. -/
theorem theorem4_completed (hγ : BorelRows.gamma μ φ < 1) (hN : 0 < N) :
    let W := fun x : Fin N → X => Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, φ (x i) (x j))
    Integrable W (Measure.pi fun _ => μ) ∧
      (∫ x, W x ∂(Measure.pi fun _ => μ)) ≤ 2 / (1 - (BorelRows.gamma μ φ).toReal) := by
  have h := theorem4_ae hp hd hc ((gamma_le μ φ).trans_lt hγ) hN
  have ht := ENNReal.toReal_mono (hγ.trans ENNReal.one_lt_top).ne (gamma_le μ φ)
  exact ⟨h.1, h.2.trans (div_le_div_of_nonneg_left (by norm_num)
    (sub_pos.mpr (BorelRows.small hγ)) (sub_le_sub_left ht 1))⟩

end JabinWang
