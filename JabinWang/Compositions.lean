import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting positive compositions

Lemma 7 of Jabin and Wang counts the possible multiplicities on a fixed support.
Subtracting one from each entry turns the problem into a stars and bars count.
-/

namespace JabinWang

/-- Ordered positive parts of `q` indexed by `Fin p`, with the bounds from Lemma 7. -/
abbrev PositiveTuple (q p : ℕ) :=
  { b : Fin p → ℕ // (∀ i, 1 ≤ b i ∧ b i ≤ q) ∧ ∑ i, b i = q }

/-- Reserve one unit for each of the `p` parts and distribute the remaining `q - p` units. -/
def positiveTupleEquiv {q p : ℕ} (hpq : p ≤ q) :
    PositiveTuple q p ≃ { a : Fin p → ℕ // ∑ i, a i = q - p } where
  toFun b := ⟨fun i => b.1 i - 1, by
    rw [Finset.sum_tsub_distrib _ (f := b.1) (g := fun _ => 1) (fun i _ => (b.2.1 i).1)]
    simp [b.2.2]⟩
  invFun a := by
    have hsum : ∑ i, (a.1 i + 1) = q := by
      rw [Finset.sum_add_distrib]
      simp [a.2, Nat.sub_add_cancel hpq]
    refine ⟨fun i => a.1 i + 1, ?_, hsum⟩
    intro i
    refine ⟨Nat.succ_pos _, ?_⟩
    exact (Finset.single_le_sum (f := fun j => a.1 j + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
  left_inv b := Subtype.ext (funext fun i => Nat.sub_add_cancel (b.2.1 i).1)
  right_inv a := Subtype.ext (funext fun i => Nat.add_sub_cancel (a.1 i) 1)

/-- Lemma 7. There are `(q - 1).choose (p - 1)` positive ordered compositions of length `p`. -/
theorem card_positiveTuple {q p : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    Nat.card (PositiveTuple q p) = (q - 1).choose (p - 1) := by
  rw [Nat.card_congr (positiveTupleEquiv hpq),
    Nat.card_congr (Sym.equivNatSumOfFintype (Fin p) (q - p)).symm,
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_sub_of_le hpq]
  exact Nat.choose_symm_of_eq_add (by omega)

end JabinWang
