import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Multi-indices and their multiplicities

Section 3, equation (48) of Jabin and Wang. Both the positions and the
labels are numbered from zero in Lean.
-/

namespace JabinWang
open Finset

/-- The space `T_{q,p}` of length-`p` words on `q` labels. -/
abbrev MultiIndex (q p : ℕ) := Fin p → Fin q

variable {q p : ℕ}

/-- The component of the multiplicity vector `Φ_{q,p}(I)` at label `a`. -/
def multiplicity (I : MultiIndex q p) (a : Fin q) : ℕ :=
  (univ.filter fun k => I k = a).card

theorem card_multiIndex (q p : ℕ) : Fintype.card (MultiIndex q p) = q ^ p := by
  simp [MultiIndex]

theorem sum_multiplicity (I : MultiIndex q p) : ∑ a, multiplicity I a = p := by
  have h : Set.MapsTo I (univ : Finset (Fin p)) (univ : Finset (Fin q)) :=
    fun _ _ => mem_univ _
  simpa [multiplicity] using (card_eq_sum_card_fiberwise h).symm

/-- The effective set `E_{q,p}` consists of the words with no singleton label. -/
def effective (q p : ℕ) : Finset (MultiIndex q p) :=
  univ.filter fun I => ∀ a, multiplicity I a ≠ 1

@[simp] theorem mem_effective {I : MultiIndex q p} :
    I ∈ effective q p ↔ ∀ a, multiplicity I a ≠ 1 := by
  simp [effective]

/-- Each label in the image of an effective word occupies at least two positions. -/
theorem support_card_le_half {I : MultiIndex q p} (h : I ∈ effective q p) :
    (univ.image I).card ≤ p / 2 := by
  have htwo : 2 * (univ.image I).card ≤ (univ : Finset (Fin p)).card := by
    apply mul_card_image_le_card
    intro a ha
    obtain ⟨k, hk, he⟩ := mem_image.mp ha
    have hpos : 0 < multiplicity I a := card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, he⟩⟩
    have hne := mem_effective.mp h a
    change 2 ≤ multiplicity I a
    omega
  rw [card_univ, Fintype.card_fin] at htwo
  omega

end JabinWang
