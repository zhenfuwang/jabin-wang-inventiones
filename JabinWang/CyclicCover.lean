import JabinWang.Finner
import JabinWang.MarginalDensity
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A cyclic cover of the particle labels

Translate any k distinct labels by all N shifts. Each coordinate
occurs exactly k times. The exponential estimate therefore has factor
N/k, including when k does not divide N.
-/

namespace JabinWang
open MeasureTheory Function Finset

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} [NeZero N]
  {a : Fin k ↪ Fin N} {φ : (Fin k → X) → ℝ}

def shiftLabels (a : Fin k ↪ Fin N) (l : Fin N) : Fin k ↪ Fin N :=
  a.trans (Equiv.addLeft l).toEmbedding

def coveringShifts (a : Fin k ↪ Fin N) (i : Fin N) : Finset (Fin N) :=
  univ.image (fun j => i - a j)

theorem coveringShifts_card (a : Fin k ↪ Fin N) (i : Fin N) :
    (coveringShifts a i).card = k := by
  have hi : Injective (fun j => i - a j) := fun _ _ h => a.injective (sub_right_injective h)
  rw [coveringShifts, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

omit [MeasurableSpace X] in
theorem projection_update {i l : Fin N} (hl : l ∉ coveringShifts a i) (x : Fin N → X) (y : X) :
    (update x i y) ∘ shiftLabels a l = x ∘ shiftLabels a l := by
  ext j
  exact update_of_ne (show shiftLabels a l j ≠ i from fun he =>
    hl (mem_image.mpr ⟨j, mem_univ j, sub_eq_iff_eq_add.mpr he.symm⟩)) _ _

noncomputable def cyclicTest (a : Fin k ↪ Fin N) (φ : (Fin k → X) → ℝ) (x : Fin N → X) : ℝ :=
  (∑ l, φ (x ∘ shiftLabels a l)) / k

omit [NeZero N] in
theorem BoundedObservable.projection (h : BoundedObservable φ) (a : Fin k ↪ Fin N) :
    BoundedObservable (fun x : Fin N → X => φ (x ∘ a)) :=
  h.comp (measurable_pi_lambda _ fun j => measurable_pi_apply (a j))

theorem BoundedObservable.cyclic (h : BoundedObservable φ) (a : Fin k ↪ Fin N) :
    BoundedObservable (cyclicTest a φ) :=
  BoundedObservable.sum_div (fun l => h.projection (shiftLabels a l)) k

omit [NeZero N] in
theorem logMoment_projection (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) (h : BoundedObservable φ) :
    logMoment (Measure.pi fun _ => μ) (fun x : Fin N → X => φ (x ∘ a)) =
      logMoment (Measure.pi fun _ => μ) φ := by
  have he := measurePreserving_projection μ a
  unfold logMoment
  congr 1
  refine (integral_map_of_stronglyMeasurable he.measurable
    h.exponential.measurable.stronglyMeasurable).symm.trans ?_
  rw [he.map_eq]

theorem logMoment_cyclic (μ : Measure X) [IsProbabilityMeasure μ]
    (hk : 0 < k) (a : Fin k ↪ Fin N) (h : BoundedObservable φ) :
    logMoment (Measure.pi fun _ => μ) (cyclicTest a φ) ≤
      N * logMoment (Measure.pi fun _ => μ) φ / k := by
  refine (logMoment_cover μ hk (coveringShifts_card a)
    (fun l => h.projection (shiftLabels a l))
    (fun _ _ hl x y => congrArg φ (projection_update hl x y))).trans_eq ?_
  simp only [fun l => logMoment_projection μ (shiftLabels a l) h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end JabinWang
