import JabinWang.PopulationEntropy
import Mathlib.Data.EReal.Operations

/-!
# The large deviation functional and its unique minimizer
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

/-- Section 2.2. Infinite entropy contributes +∞, including comparison
laws singular with respect to the sampling law. -/
noncomputable def deviationFunctional (μ : Measure X) (K : X → X → ℝ) (ν : Measure X) : EReal :=
  (klDiv ν μ : EReal) - (populationInteraction ν K : EReal)

noncomputable def deviationInfimum (μ : Measure X) (K : X → X → ℝ) : EReal :=
  ⨅ ν : Measure X, ⨅ _ : IsProbabilityMeasure ν, deviationFunctional μ K ν

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem deviationFunctional_infinite (hD : klDiv ν μ = ∞) : deviationFunctional μ K ν = ⊤ := by
  rw [deviationFunctional,hD,EReal.coe_ennreal_top,EReal.top_sub_coe]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem deviationFunctional_finite (hD : klDiv ν μ ≠ ∞) :
    deviationFunctional μ K ν = (((klDiv ν μ).toReal - populationInteraction ν K : ℝ) : EReal) := by
  rw [deviationFunctional,EReal.coe_sub,EReal.coe_ennreal_toReal hD]

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

variable (hB : 0 ≤ B)
include hB

theorem deviationFunctional_lower (hD : klDiv ν μ ≠ ∞) :
    (((1 - 8 * Real.exp 1 ^ 2 * B) * (klDiv ν μ).toReal : ℝ) : EReal) ≤
      deviationFunctional μ K ν := by
  rw [deviationFunctional_finite hD,EReal.coe_le_coe_iff]
  have h := abs_populationInteraction_le hK hc hg hb hlp hB hD
  linarith [(le_abs_self _).trans h]

theorem deviationFunctional_self : deviationFunctional μ K μ = 0 := by
  have hu := abs_populationInteraction_le (ν := μ) hK hc hg hb hlp hB (by simp)
  have hz : populationInteraction μ K = 0 := abs_nonpos_iff.mp (by simpa using hu)
  simp [deviationFunctional,hz]

variable (hs : 8 * Real.exp 1 ^ 2 * B < 1)
include hs

theorem deviationFunctional_pos (hne : ν ≠ μ) : 0 < deviationFunctional μ K ν := by
  by_cases hD : klDiv ν μ = ∞
  · rw [deviationFunctional_infinite hD]
    exact EReal.coe_lt_top 0
  have hh : 0 < (klDiv ν μ).toReal :=
    ENNReal.toReal_pos (mt klDiv_eq_zero_iff.mp hne) hD
  exact (EReal.coe_pos.mpr (mul_pos (sub_pos.mpr hs) hh)).trans_le
    (deviationFunctional_lower hK hc hg hb hlp hB hD)

theorem deviationFunctional_eq_zero_iff : deviationFunctional μ K ν = 0 ↔ ν = μ := by
  constructor
  · intro h
    by_contra hn
    exact (deviationFunctional_pos hK hc hg hb hlp hB hs hn).ne' h
  · rintro rfl
    exact deviationFunctional_self hK hc hg hb hlp hB

/-- The infimum in Section 2.2, taken over all probability measures. -/
theorem deviationInfimum_eq_zero : deviationInfimum μ K = 0 := by
  refine le_antisymm (iInf₂_le_of_le μ (inferInstance : IsProbabilityMeasure μ)
    (deviationFunctional_self hK hc hg hb hlp hB).le) ?_
  refine le_iInf₂ fun ν hν => ?_
  by_cases he : ν = μ
  · rw [he,deviationFunctional_self hK hc hg hb hlp hB]
  exact (deviationFunctional_pos hK hc hg hb hlp hB hs he).le

end JabinWang
