import JabinWang.ReflectedFields
import JabinWang.ReferenceTimeEquation

/-!
# Extension from the finite time slab

The spatial and time derivative identities are tested on the original
interval. Reflection only serves to regularize the logarithmic test.
The extension is not required to satisfy the original PDE off the slab.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {E : Type*} {t c G A L B : ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

/-- The reference data can be extended to allow ordinary convolution on
the ambient Euclidean space. Both endpoints and all fields used in the
logarithmic tests agree with the originals. -/
theorem ReferenceSlab.extend (h : ReferenceSlab r P R t) (ht : 0 < t)
    (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hA : 0 ≤ A)
    (hlp : ∀ s ∈ Icc 0 t, LpGrowth (torusVolume d) (fun x => ∑ k, |(P s).hess k x|) A)
    (hb : TimeGrowth R P t L B) (htime : ReferenceTimeEquation r R.dt t) :
    ∃ r' P', ∃ R' : ReferenceEquation (Cell d) E, TorusReferenceMoments r' P' R' ∧ EqOn r' r (Icc 0 t) ∧
      EqOn P' P (Icc 0 t) ∧ EqOn R'.dt R.dt (Icc 0 t) := by
  obtain ⟨a, ha, hsp, ha'⟩ := h.goodSlice ht hb
  obtain ⟨hdt, hH⟩ := h.reflectedMoments ha hA hlp hb ha'
  have hi := time_integrable_on_slab ha hdt
  have hw := htime.balance ht h.continuous h.bounded hi
  have hpath := hw.paths ht h.continuous h.bounded hi
  refine ⟨_, _, _, h.reflected ha hsp hc hlo hg hdt hH hpath, ?_, ?_, reflectEquation_eq ha⟩
  · exact fun s hs => congrArg r (reflectedTime_eq hs a)
  · exact fun s hs => congrArg P (reflectedTime_eq hs a)

end JabinWang
