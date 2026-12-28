import JabinWang.PairSupport
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Definition 3 and the three blocks of a reduced word
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

/-- Number of labels occurring at least twice, denoted by n_I in (61). -/
def repeatedCount (I : MultiIndex N p) :=
  (univ.filter fun b => 1 < multiplicity I b).card

theorem used_count (I : MultiIndex N p) :
    singletonCount I + repeatedCount I = (univ.image I).card := by
  let S := univ.filter fun b => multiplicity I b = 1
  let R := univ.filter fun b => 1 < multiplicity I b
  have hd : Disjoint S R := by
    rw [disjoint_left]
    intro b hb hr
    exact (ne_of_lt (mem_filter.mp hr).2) (mem_filter.mp hb).2.symm
  have he : S ∪ R = univ.image I := by
    ext b
    simp only [S,R,mem_union,mem_filter,mem_univ,true_and,mem_image_iff_multiplicity_pos]
    omega
  exact (card_union_of_disjoint hd).symm.trans (congrArg Finset.card he)

/-- Place unused labels strictly after every possible positive multiplicity.
The extra unit separates them from singletons even for the empty word. -/
def wordKey (I : MultiIndex N p) (b : Fin N) : ℕ :=
  if multiplicity I b = 0 then p + 2 else multiplicity I b

theorem multiplicity_le_length (I : MultiIndex N p) (b : Fin N) :
    multiplicity I b ≤ p := by
  exact (single_le_sum (f := multiplicity I) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans_eq
    (sum_multiplicity I)

theorem wordKey_one (I : MultiIndex N p) (b : Fin N) :
    wordKey I b ≤ 1 ↔ multiplicity I b = 1 := by
  unfold wordKey
  split <;> omega

theorem wordKey_used (I : MultiIndex N p) (b : Fin N) :
    wordKey I b ≤ p ↔ 0 < multiplicity I b := by
  have := multiplicity_le_length I b
  unfold wordKey
  split <;> omega

/-- Definition 3. The positive multiplicities increase weakly and all
unused labels occur at the end of the multiplicity vector. -/
def Reduced (I : MultiIndex N p) : Prop := Monotone (wordKey I)

namespace Reduced

theorem singleton (h : Reduced I) (b : Fin N) :
    b.val < singletonCount I ↔ multiplicity I b = 1 := by
  have ht := Tuple.lt_card_le_iff_apply_le_of_monotone (wordKey I) 1 h b
  simpa only [Fintype.card_subtype, wordKey_one,singletonCount] using ht

theorem used (h : Reduced I) (b : Fin N) :
    b.val < singletonCount I + repeatedCount I ↔ 0 < multiplicity I b := by
  have ht := Tuple.lt_card_le_iff_apply_le_of_monotone (wordKey I) p h b
  have he : univ.filter (fun c => wordKey I c ≤ p) = univ.image I := by
    ext c
    simp only [mem_filter, mem_univ, true_and, wordKey_used, mem_image_iff_multiplicity_pos]
  rw [used_count]
  rw [Fintype.card_subtype,he,wordKey_used] at ht
  exact ht

theorem repeated (h : Reduced I) (b : Fin N) :
    singletonCount I ≤ b.val ∧ b.val < singletonCount I + repeatedCount I ↔
      1 < multiplicity I b := by
  have := h.singleton b
  have := h.used b
  omega

theorem unused (h : Reduced I) (b : Fin N) :
    singletonCount I + repeatedCount I ≤ b.val ↔ multiplicity I b = 0 := by
  have := h.used b
  omega

end Reduced

theorem reduced_iff (I : MultiIndex N p) :
    Reduced I ↔
      (∀ b : Fin N, b.val < singletonCount I + repeatedCount I → 0 < multiplicity I b) ∧
      (∀ b c : Fin N, b ≤ c → c.val < singletonCount I + repeatedCount I →
        multiplicity I b ≤ multiplicity I c) ∧
      (∀ b : Fin N, singletonCount I + repeatedCount I ≤ b.val → multiplicity I b = 0) := by
  constructor
  · intro h
    refine ⟨fun b => (h.used b).mp,?_,fun b => (h.unused b).mp⟩
    intro b c hbc hc
    have hb := (h.used b).mp (lt_of_le_of_lt hbc hc)
    have hp := (h.used c).mp hc
    simpa only [wordKey,if_neg hb.ne',if_neg hp.ne'] using h hbc
  rintro ⟨hp,hm,hz⟩ b c hbc
  by_cases hc : c.val < singletonCount I + repeatedCount I
  · have hb := hp b (lt_of_le_of_lt hbc hc)
    simpa only [wordKey,if_neg hb.ne',if_neg (hp c hc).ne'] using hm b c hbc hc
  rw [wordKey,wordKey,if_pos (hz c (le_of_not_gt hc))]
  split
  · exact le_rfl
  exact (multiplicity_le_length I b).trans (Nat.le_add_right _ _)

end JabinWang
