import JabinWang.PairSupport
import JabinWang.SignatureCount
import JabinWang.Exponential

/-!
# A weighted count over joint supports

In the moment estimate (62), a pair contributes a product of factorials
depending only on its left word. Cover the union of both supports by
`min N p` labels. On each alphabet there are at most `4 ^ p` signatures
for the left word, and the right word can be counted without constraints.
-/

namespace JabinWang
open Finset

variable {N p : ℕ}

/-- The factorial weight appearing after integration over the product law. -/
def wordWeight (I : MultiIndex N p) : ℕ := ∏ a, (multiplicity I a).factorial

/-- The sum of the weights of all terms not ruled out by Lemma 10. -/
def pairWeight (N p : ℕ) : ℕ :=
  ∑ w ∈ compatiblePairs N p, wordWeight w.1

private theorem sum_cover_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (U : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion U, f b ≤ ∑ a ∈ s, ∑ b ∈ U a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    rw [← sum_union_inter]
    exact Nat.le_add_right _ _

private def pairsOn (p : ℕ) (s : Finset (Fin N)) :
    Finset (MultiIndex N p × MultiIndex N p) :=
  let W := Fintype.piFinset fun _ : Fin p => s
  W ×ˢ W

private theorem sum_pairsOn_le (s : Finset (Fin N)) (hs : s.card ≤ p) :
    (∑ w ∈ pairsOn p s, wordWeight w.1) ≤ s.card ^ p * (p.factorial * 4 ^ p) := by
  unfold pairsOn
  rw [sum_product_right]
  simp only [sum_const, smul_eq_mul, Fintype.card_piFinset_const]
  exact Nat.mul_le_mul_left _ (sum_fiber_factorials_le s hs)

/-- A single cover handles both the short and the long words. -/
theorem pairWeight_le (N p : ℕ) :
    pairWeight N p ≤ N.choose (min N p) * (min N p ^ p * (p.factorial * 4 ^ p)) := by
  let A := powersetCard (min N p) (univ : Finset (Fin N))
  have hsub : compatiblePairs N p ⊆ A.biUnion (pairsOn p) := by
    rintro ⟨I, J⟩ hIJ
    have h := (mem_compatiblePairs.mp hIJ).support_card_le
    have hu : (univ.image I ∪ univ.image J).card ≤ N := by
      simpa using card_le_univ (univ.image I ∪ univ.image J)
    obtain ⟨s, hs, hU, hcard⟩ := exists_subsuperset_card_eq
      (subset_univ (univ.image I ∪ univ.image J)) (le_min hu h)
        (by simp)
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hU, hcard⟩, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun j => hs (mem_union_left _ (mem_image_of_mem I (mem_univ j)))
    · exact Fintype.mem_piFinset.mpr fun j => hs (mem_union_right _ (mem_image_of_mem J (mem_univ j)))
  unfold pairWeight
  refine (sum_le_sum_of_subset hsub).trans ((sum_cover_le _ _ _).trans ?_)
  calc
    _ ≤ ∑ _s ∈ A, min N p ^ p * (p.factorial * 4 ^ p) := by
      refine sum_le_sum fun s hs => ?_
      have hcard := (mem_powersetCard.mp hs).2
      exact (sum_pairsOn_le s (hcard.le.trans (min_le_right N p))).trans_eq (by rw [hcard])
    _ = _ := by simp [A, card_powersetCard]

/-- The normalization by `N ^ p * p!` leaves a bound independent of the number
of particles. For `p > N` the only covering alphabet is the entire set. -/
theorem pairWeight_real_le (N p : ℕ) :
    (pairWeight N p : ℝ) ≤ (N : ℝ) ^ p * p.factorial * (4 * Real.exp 1) ^ p := by
  have hbin : (N.choose (min N p) : ℝ) * (↑(min N p) : ℝ) ^ p ≤
      Real.exp p * (N : ℝ) ^ p := by
    rcases le_total p N with h | h
    · rw [min_eq_right h]
      exact choose_mul_pow_le_exp N p
    · rw [min_eq_left h, Nat.choose_self, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (Real.one_le_exp (Nat.cast_nonneg p)) (by positivity)
  refine (Nat.cast_le.mpr (pairWeight_le N p)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hbin (by positivity : (0 : ℝ) ≤ p.factorial * 4 ^ p)).trans_eq ?_
  rw [mul_pow, Real.exp_one_pow]
  ac_rfl

end JabinWang
