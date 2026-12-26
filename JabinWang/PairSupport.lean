import JabinWang.PairIndex
import Mathlib.Data.Finset.Powerset

/-!
# Counting pairs that can survive double cancellation

The two conditions on the right word in Lemma 10 can be stated without
sorting or permuting the particle labels.
-/

namespace JabinWang
open Finset

variable {N p : ℕ}

/-- The two conditions defining the set of right words in Lemma 10. -/
theorem compatible_iff (I J : MultiIndex N p) :
    Compatible I J ↔
      (∀ b, multiplicity I b = 1 → 1 ≤ multiplicity J b) ∧
      (∀ b, multiplicity I b = 0 → multiplicity J b ≠ 1) := by
  constructor
  · intro h
    constructor <;> intro b hb <;> have := h b <;> omega
  · rintro ⟨h1, h0⟩ b
    specialize h1 b
    specialize h0 b
    omega

/-- All pairs allowed by Lemma 10, including those that vanish for other reasons. -/
def compatiblePairs (N p : ℕ) : Finset (MultiIndex N p × MultiIndex N p) :=
  univ.filter fun w => Compatible w.1 w.2

@[simp] theorem mem_compatiblePairs {I J : MultiIndex N p} :
    (I, J) ∈ compatiblePairs N p ↔ Compatible I J := by
  simp [compatiblePairs]

theorem mem_image_iff_multiplicity_pos (I : MultiIndex N p) (b : Fin N) :
    b ∈ univ.image I ↔ 0 < multiplicity I b := by
  simp [multiplicity, card_pos, Finset.Nonempty]

/-- Each label in the union contributes at least two of the `2 * p` endpoints. -/
theorem Compatible.support_card_le {I J : MultiIndex N p} (h : Compatible I J) :
    (univ.image I ∪ univ.image J).card ≤ p := by
  have htotal : 2 * (univ.image I ∪ univ.image J).card ≤ 2 * p := by
    calc
      _ = ∑ _b ∈ univ.image I ∪ univ.image J, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ univ.image I ∪ univ.image J, (multiplicity I b + multiplicity J b) := by
        refine sum_le_sum fun b hb => ?_
        rw [mem_union, mem_image_iff_multiplicity_pos, mem_image_iff_multiplicity_pos] at hb
        have := h b
        omega
      _ ≤ ∑ b, (multiplicity I b + multiplicity J b) := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * p := by rw [sum_add_distrib, sum_multiplicity, sum_multiplicity, two_mul]
  omega

/-- The number `m_I` in (61). -/
def singletonCount (I : MultiIndex N p) : ℕ :=
  (univ.filter fun b => multiplicity I b = 1).card

/-- Multiplicity one contributes one position and all other used labels contribute two. -/
theorem twice_card_image_le (I : MultiIndex N p) :
    2 * (univ.image I).card ≤ p + singletonCount I := by
  calc
    _ = ∑ _b ∈ univ.image I, 2 := by simp [mul_comm]
    _ ≤ ∑ b ∈ univ.image I, (multiplicity I b + if multiplicity I b = 1 then 1 else 0) := by
      refine sum_le_sum fun b hb => ?_
      rw [mem_image_iff_multiplicity_pos] at hb
      split <;> omega
    _ ≤ ∑ b, (multiplicity I b + if multiplicity I b = 1 then 1 else 0) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp [sum_add_distrib, sum_multiplicity, singletonCount]

/-- Each new label costs two positions in `J`. Each singleton in `I` already
requires a position in `J`. This is the constraint in Section 5.2.3. -/
theorem Compatible.new_labels_le {I J : MultiIndex N p} (h : Compatible I J) :
    singletonCount I + 2 * (univ.image J \ univ.image I).card ≤ p := by
  let S := univ.image J \ univ.image I
  calc
    _ = ∑ b : Fin N, ((if multiplicity I b = 1 then 1 else 0) +
          (if b ∈ S then 2 else 0)) := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      have heq : univ.filter (fun b => b ∈ S) = S := by ext; simp
      rw [heq]
      simp [singletonCount, S, mul_comm]
    _ ≤ ∑ b, multiplicity J b := by
      refine sum_le_sum fun b _ => ?_
      have := h b
      simp only [S, mem_sdiff, mem_image_iff_multiplicity_pos]
      split_ifs <;> omega
    _ = p := sum_multiplicity J

end JabinWang
