import JabinWang.Counting

/-!
# One distinguished label

In Section 4 the label of the fixed particle can occur once. For words
of even length the same support bound still holds. This gives a direct
count without removing a position and relabeling the other particles.
-/

namespace JabinWang
open Finset

variable {N p k : ℕ}

/-- Only the distinguished label `a` may be a singleton. -/
def admissible (a : Fin N) (p : ℕ) : Finset (MultiIndex N p) :=
  univ.filter fun I => ∀ b, b ≠ a → multiplicity I b ≠ 1

@[simp] theorem mem_admissible {a : Fin N} {I : MultiIndex N p} :
    I ∈ admissible a p ↔ ∀ b, b ≠ a → multiplicity I b ≠ 1 := by
  simp [admissible]

/-- The support costs two positions per label, with a possible saving of one. -/
theorem twice_support_card_le {a : Fin N} {I : MultiIndex N p}
    (hI : I ∈ admissible a p) : 2 * (univ.image I).card ≤ p + 1 := by
  let count := fun b => multiplicity I b + if b = a then 1 else 0
  calc
    _ = ∑ _b ∈ univ.image I, 2 := by simp [mul_comm]
    _ ≤ ∑ b ∈ univ.image I, count b := by
      apply sum_le_sum
      intro b hb
      obtain ⟨j, hj, he⟩ := mem_image.mp hb
      have hpos : 0 < multiplicity I b := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, he⟩⟩
      unfold count
      split
      · omega
      · next h =>
          have := mem_admissible.mp hI b h
          omega
    _ ≤ ∑ b, count b := sum_le_sum_of_subset (subset_univ _)
    _ = p + 1 := by simp [count, sum_add_distrib, sum_multiplicity]

/-- Cover by `k`-element alphabets even when `a` occurs exactly once. -/
theorem card_admissible_le (a : Fin N) (hk : k ≤ N) :
    (admissible a (2 * k)).card ≤ N.choose k * k ^ (2 * k) := by
  apply card_le_of_support_card_le _ hk
  intro I hI
  have := twice_support_card_le hI
  omega

end JabinWang
