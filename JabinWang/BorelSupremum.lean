import JabinWang.AnalyticMeasure
import JabinWang.Theorem4

/-!
# The pointwise row envelope of a Borel kernel
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace BorelRows

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ]

/-- The projection need only be measurable for the completed probability law. -/
theorem projection {s : Set (X × Y)} (hs : MeasurableSet s) :
    NullMeasurableSet (Prod.fst '' s) μ := by
  letI := upgradeStandardBorel X
  exact analytic_nullMeasurableSet (hs.analyticSet_image measurable_fst) μ

/-- The index set need not be countable. Upper rays of the supremum are
projections of Borel sets, even when the supremum is not attained. -/
theorem measurable_sup {f : X → Y → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    AEMeasurable (fun x => ⨆ z, f x z) μ := by
  apply NullMeasurable.aemeasurable
  change Measurable (fun x : NullMeasurableSpace X μ => ⨆ z, f x z)
  apply measurable_of_Ioi
  intro a
  change NullMeasurableSet {x | a < ⨆ z, f x z} μ
  have h : {x | a < ⨆ z, f x z} = Prod.fst '' {p : X × Y | a < uncurry f p} := by
    ext x
    simp only [mem_setOf_eq, lt_iSup_iff, mem_image]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨(x, z), hz, rfl⟩
    · rintro ⟨⟨y, z⟩, hz, rfl⟩
      exact ⟨z, hz⟩
  rw [h]
  exact projection (measurableSet_lt measurable_const hf)

omit [MeasurableSpace X] [StandardBorelSpace X] in
/-- The value on an unbounded row is infinity. All diagonal values count. -/
noncomputable def envelope (φ : X → X → ℝ) (x : X) : ℝ≥0∞ := ⨆ z, ‖φ x z‖ₑ

variable {φ : X → X → ℝ}

theorem measurable_envelope (hφ : Measurable (uncurry φ)) :
    AEMeasurable (envelope φ) μ :=
  measurable_sup (f := fun x z => ‖φ x z‖ₑ) hφ.enorm

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem toReal_envelope (φ : X → X → ℝ) (x : X) :
    (envelope φ x).toReal = rowSup φ x := by
  rw [envelope, ENNReal.toReal_iSup (fun _ => enorm_ne_top)]
  simp only [rowSup, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The real-valued `rowSup` uses zero on unbounded rows. Its measurability
does not require any finiteness hypothesis on the row norms. -/
theorem measurable_rowSup (hφ : Measurable (uncurry φ)) :
    AEStronglyMeasurable (rowSup φ) μ := by
  simpa only [toReal_envelope] using
    (measurable_envelope (μ := μ) hφ).ennreal_toReal.aestronglyMeasurable

end BorelRows

end JabinWang
