import JabinWang.PairSupport
import Mathlib.Data.Finset.Powerset

/-!
# Counting the compatible right words

For a fixed left word, each of its singleton labels needs a position on the
right. Each new label needs at least two positions. We enlarge the set of new
labels to a fixed size before counting the possible words.
-/

namespace JabinWang

open Finset

variable {N p : ℕ}

/-- Right words that survive the singleton test for a fixed left word. -/
def rightWords (I : MultiIndex N p) : Finset (MultiIndex N p) :=
  univ.filter fun J => Compatible I J

@[simp] theorem mem_rightWords {I J : MultiIndex N p} :
    J ∈ rightWords I ↔ Compatible I J := by
  simp [rightWords]

/-- A binomial bound for the set in Lemma 11, valid for any word length up to N. -/
theorem card_rightWords_le (I : MultiIndex N p) (hp : p ≤ N) :
    (rightWords I).card ≤ N.choose ((p - singletonCount I) / 2) * p ^ p := by
  let d := (p - singletonCount I) / 2
  let A := powersetCard d (univ : Finset (Fin N))
  let words (s : Finset (Fin N)) := Fintype.piFinset fun _ : Fin p => univ.image I ∪ s
  have hcover : rightWords I ⊆ A.biUnion words := by
    intro J hJ
    have hnew : (univ.image J \ univ.image I).card ≤ d := by
      have := (mem_rightWords.mp hJ).new_labels_le
      omega
    obtain ⟨s, hs, hsub, hcard⟩ := exists_subsuperset_card_eq
      (subset_univ (univ.image J \ univ.image I)) hnew (by
        rw [card_univ, Fintype.card_fin]
        omega)
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : J i ∈ univ.image I
    · exact mem_union_left _ hi
    · exact mem_union_right _ (hs (mem_sdiff.mpr ⟨mem_image_of_mem J (mem_univ i), hi⟩))
  have hwords (s : Finset (Fin N)) (hs : s ∈ A) : (words s).card ≤ p ^ p := by
    have hcard : s.card = d := (mem_powersetCard.mp hs).2
    have hI : (univ.image I).card ≤ p := by
      simpa using (card_image_le (s := univ) (f := I))
    have htwice := twice_card_image_le I
    unfold words
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left ((card_union_le _ _).trans (by omega)) _
  have h := (card_le_card hcover).trans (card_biUnion_le_card_mul A words (p ^ p) hwords)
  simpa only [A, d, card_powersetCard, card_univ, Fintype.card_fin] using h

end JabinWang
