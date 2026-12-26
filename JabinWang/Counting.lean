import JabinWang.MultiIndex
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting effective multi-indices

The first two inequalities of Lemma 9, equation (49). Covering by
small alphabets will also work when the cancellation argument allows one
distinguished label to occur just once in a word of even length.
-/

namespace JabinWang
open Finset

variable {q p m : ℕ}

/-- Words taking all their values in some set of `m` labels. -/
private def coveredWords (q p m : ℕ) : Finset (MultiIndex q p) :=
  (powersetCard m (univ : Finset (Fin q))).biUnion fun s =>
    Fintype.piFinset fun _ : Fin p => s

private theorem mem_coveredWords {I : MultiIndex q p} (h : (univ.image I).card ≤ m)
    (hm : m ≤ q) : I ∈ coveredWords q p m := by
  obtain ⟨s, hs, hsub, hcard⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.image I)) h (by simpa using hm)
  exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hsub, hcard⟩,
    Fintype.mem_piFinset.mpr fun k => hs (mem_image_of_mem I (mem_univ k))⟩

private theorem card_coveredWords_le (q p m : ℕ) :
    (coveredWords q p m).card ≤ q.choose m * m ^ p := by
  unfold coveredWords
  have h := card_biUnion_le_card_mul (powersetCard m (univ : Finset (Fin q)))
    (fun s => Fintype.piFinset fun _ : Fin p => s) (m ^ p) (by
      intro s hs
      rw [Fintype.card_piFinset_const, (mem_powersetCard.mp hs).2])
  simpa only [card_powersetCard, card_univ, Fintype.card_fin] using h

/-- Cover every support by an alphabet of exactly `m` labels.
This estimate avoids a sum over possible support sizes. -/
theorem card_le_of_support_card_le (S : Finset (MultiIndex q p))
    (hm : m ≤ q) (hS : ∀ I ∈ S, (univ.image I).card ≤ m) :
    S.card ≤ q.choose m * m ^ p :=
  (card_le_card fun I hI => mem_coveredWords (hS I hI) hm).trans (card_coveredWords_le q p m)

/-- First inequality of (49). The upper bound also holds for `q < p`. -/
theorem card_effective_le_sum (q : ℕ) (hp : 1 ≤ p) :
    (effective q p).card ≤ ∑ l ∈ Icc 1 (p / 2), q.choose l * l ^ p := by
  have hsub : effective q p ⊆ (Icc 1 (p / 2)).biUnion (coveredWords q p) := by
    intro I hI
    have hpos : 1 ≤ (univ.image I).card :=
      card_pos.mpr ⟨_, mem_image_of_mem I (mem_univ ⟨0, hp⟩)⟩
    have hq : (univ.image I).card ≤ q := by
      simpa using (card_le_univ (univ.image I))
    exact mem_biUnion.mpr ⟨_, mem_Icc.mpr ⟨hpos, support_card_le_half hI⟩,
      mem_coveredWords le_rfl hq⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun l _ => card_coveredWords_le q p l))

/-- The binomial coefficients increase up to the middle of each row. -/
private theorem choose_le_choose_to_half {l : ℕ} (hl : l ≤ m) (hm : m ≤ q / 2) :
    q.choose l ≤ q.choose m := by
  induction hl with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Second inequality of (49), with natural division throughout. -/
theorem sum_le_floor_bound (hpq : p ≤ q) :
    (∑ l ∈ Icc 1 (p / 2), q.choose l * l ^ p) ≤
      p / 2 * q.choose (p / 2) * (p / 2) ^ p := by
  calc
    _ ≤ ∑ _l ∈ Icc 1 (p / 2), q.choose (p / 2) * (p / 2) ^ p := by
      apply sum_le_sum
      intro l hl
      have h := (mem_Icc.mp hl).2
      exact Nat.mul_le_mul (choose_le_choose_to_half h (by omega)) (Nat.pow_le_pow_left h p)
    _ = _ := by simp [mul_assoc]

end JabinWang
