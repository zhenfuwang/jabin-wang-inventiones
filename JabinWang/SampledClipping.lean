import JabinWang.SampledEnvelope

/-!
# Attaining the essential row envelope with a doubly centered version
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace SampledRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → X → ℝ}

/-- Discard values above the measured size of the row. This cannot affect
a diagonal entry, even at a point of zero mass. -/
theorem clip (μ : Measure X) [IsProbabilityMeasure μ] (hφ : Measurable (uncurry φ)) :
    ∃ ψ, Measurable (uncurry ψ) ∧ Agreement μ φ ψ ∧
      ∀ x z, ‖ψ x z‖ₑ ≤ size μ φ x := by
  let ψ := fun x z => if ‖φ x z‖ₑ ≤ size μ φ x then φ x z else 0
  have hs := measurableSet_le hφ.enorm ((measurable_size (μ := μ) hφ).comp measurable_fst)
  refine ⟨ψ, Measurable.ite hs hφ measurable_const, ⟨?_, ?_⟩, ?_⟩
  · have h : ∀ᵐ p ∂μ.prod μ, ‖φ p.1 p.2‖ₑ ≤ size μ φ p.1 := by
      apply (Measure.ae_prod_iff_ae_ae hs).mpr
      refine ae_of_all μ fun x => ?_
      exact (ae_le_essSup (μ := μ) (f := fun z => ‖φ x z‖ₑ)).mono fun _ hz =>
        hz.trans (le_max_left _ _)
    exact h.mono fun _ hp => (if_pos hp).symm
  · exact ae_of_all μ fun x => (if_pos (show ‖φ x x‖ₑ ≤ size μ φ x from le_max_right _ _)).symm
  · intro x z
    unfold ψ
    split
    · assumption
    · simp

/-- Zero out the exceptional rows and columns together. The two sets may
differ. Changing any one column in a null set of columns preserves each
of the good row integrals, and conversely. -/
theorem repair (hφ : Measurable (uncurry φ)) (hc : Centered μ φ) :
    ∃ ψ, Measurable (uncurry ψ) ∧ DoubleCentered μ ψ ∧ Agreement μ φ ψ ∧
      ∀ x z, ‖ψ x z‖ₑ ≤ ‖φ x z‖ₑ := by
  let R := fun x => ∫ z, φ x z ∂μ
  let C := fun z => ∫ x, φ x z ∂μ
  have hR : Measurable R := hφ.stronglyMeasurable.integral_prod_right.measurable
  have hC : Measurable C := hφ.stronglyMeasurable.integral_prod_left.measurable
  let ψ := fun x z => if R x = 0 ∧ C z = 0 then φ x z else 0
  refine ⟨ψ, Measurable.ite ((measurableSet_eq_fun (hR.comp measurable_fst)
    measurable_const).inter (measurableSet_eq_fun (hC.comp measurable_snd) measurable_const))
    hφ measurable_const, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro z
    by_cases hz : C z = 0
    · refine (integral_congr_ae ?_).trans (show ∫ x, φ x z ∂μ = 0 from hz)
      exact hc.row.mono fun _ hx => if_pos ⟨hx, hz⟩
    · simp [ψ, hz]
  · intro x
    by_cases hx : R x = 0
    · refine (integral_congr_ae ?_).trans (show ∫ z, φ x z ∂μ = 0 from hx)
      exact hc.column.mono fun _ hz => if_pos ⟨hx, hz⟩
    · simp [ψ, hx]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc.row,
      Measure.quasiMeasurePreserving_snd.ae hc.column] with p hx hz
    exact (if_pos ⟨hx,hz⟩).symm
  · filter_upwards [hc.row, hc.column] with x hx hz
    exact (if_pos ⟨hx,hz⟩).symm
  · intro x z
    unfold ψ
    split <;> simp

end SampledRows

end JabinWang
