import JabinWang.SampledKernel

/-!
# The essential row supremum with the diagonal restored
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace SampledRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ ψ : X → X → ℝ}

/-- The smallest possible row envelope up to modifications that preserve
both sampling measures. The second term accounts for equal particle labels. -/
noncomputable def size (μ : Measure X) (φ : X → X → ℝ) (x : X) : ℝ≥0∞ :=
  max (essSup (fun z => ‖φ x z‖ₑ) μ) ‖φ x x‖ₑ

theorem size_le (μ : Measure X) (φ : X → X → ℝ) (x : X) :
    size μ φ x ≤ BorelRows.envelope φ x := by
  have h (z : X) : ‖φ x z‖ₑ ≤ BorelRows.envelope φ x := le_iSup (fun y => ‖φ x y‖ₑ) z
  exact max_le (essSup_le_of_ae_le _ (ae_of_all μ h)) (h x)

variable [IsProbabilityMeasure μ]

theorem Agreement.size_eq (h : Agreement μ φ ψ) :
    size μ φ =ᵐ[μ] size μ ψ := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.pair, h.self] with x hx hd
  have he : (fun y => ‖φ x y‖ₑ) =ᵐ[μ] (fun y => ‖ψ x y‖ₑ) :=
    hx.mono fun _ h' => congrArg (‖·‖ₑ) h'
  rw [size, size, essSup_congr_ae he, hd]

/-- Strict upper levels of a section essential supremum are detected by the
positive measure of the corresponding section. -/
theorem measurable_essSup {f : X → X → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable (fun x => essSup (f x) μ) := by
  apply measurable_of_Ioi
  intro a
  let S := {p : X × X | a < uncurry f p}
  have he : (fun x => essSup (f x) μ) ⁻¹' Ioi a = {x | 0 < μ (Prod.mk x ⁻¹' S)} := by
    ext x
    have h : μ (Prod.mk x ⁻¹' S) = 0 ↔ ∀ᵐ y ∂μ, f x y ≤ a := by
      rw [ae_iff]
      simp only [not_le]
      rfl
    rw [mem_preimage, mem_Ioi, mem_setOf_eq, pos_iff_ne_zero, ne_eq, h, ← not_le]
    exact not_congr ⟨fun hs => (ae_le_essSup (μ := μ) (f := f x)).mono
      (fun _ ht => ht.trans hs), essSup_le_of_ae_le _⟩
  rw [he]
  exact measurableSet_lt measurable_const
    (measurable_measure_prodMk_left (measurableSet_lt measurable_const hf))

theorem measurable_size (hφ : Measurable (uncurry φ)) : Measurable (size μ φ) :=
  (measurable_essSup (f := fun x y => ‖φ x y‖ₑ) (μ := μ) hφ.enorm).max
    (hφ.enorm.comp (measurable_id.prodMk measurable_id))

theorem aemeasurable_size [StandardBorelSpace X]
    (hp : AEMeasurable (uncurry φ) (μ.prod μ)) (hd : AEMeasurable (fun x => φ x x) μ) :
    AEMeasurable (size μ φ) μ := by
  obtain ⟨ψ, hm, he⟩ := representative hp hd
  exact ⟨size μ ψ, measurable_size hm, he.size_eq⟩

end SampledRows

end JabinWang
