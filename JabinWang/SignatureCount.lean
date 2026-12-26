import JabinWang.Multinomial
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card

/-!
# A factorial weight for each multiplicity signature

Lemma 8 cancels the product of factorials when we group words by their
multiplicities. The remaining count is bounded by stars and bars.
-/

namespace JabinWang

open Finset

variable {N p : ℕ} {s : Finset (Fin N)}

/-- Restricting to the allowed alphabet injects signatures into multisets of size `p`. -/
private theorem card_signatures_le (hs : s.card ≤ p) : (s.piAntidiag p).card ≤ 4 ^ p := by
  let restrict (a : ↥(s.piAntidiag p)) : {b : ↥s → ℕ // ∑ x, b x = p} :=
    ⟨fun x => a.val x, (sum_coe_sort s a.val).trans (mem_piAntidiag.mp a.property).1⟩
  have hinj : Function.Injective restrict := by
    intro a b hab
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun (congrArg Subtype.val hab) ⟨i, hi⟩
    · have hz (c : ↥(s.piAntidiag p)) : c.val i = 0 :=
        by_contra fun h => hi ((mem_piAntidiag.mp c.property).2 i h)
      rw [hz a, hz b]
  rw [← Fintype.card_coe]
  calc
    _ ≤ Fintype.card (Sym ↥s p) :=
      Fintype.card_le_of_injective _ ((Sym.equivNatSumOfFintype ↥s p).symm.injective.comp hinj)
    _ = (s.card + p - 1).choose p := by rw [Sym.card_sym_eq_choose, Fintype.card_coe]
    _ ≤ 2 ^ (s.card + p - 1) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 ^ p := Nat.pow_mul 2 2 p

/-- If the alphabet has at most `p` labels, each signature contributes at most `p!`
to the sum of factorial weights over all words of length `p`. -/
theorem sum_fiber_factorials_le (s : Finset (Fin N)) (hs : s.card ≤ p) :
    (∑ I ∈ Fintype.piFinset (fun _ : Fin p => s), ∏ a : Fin N, (multiplicity I a).factorial) ≤
      p.factorial * 4 ^ p := by
  let T := Fintype.piFinset (fun _ : Fin p => s)
  have htotal {b : Fin N → ℕ} (h : ∀ i, b i ≠ 0 → i ∈ s) :
      ∑ i ∈ s, b i = ∑ i, b i :=
    sum_subset (subset_univ s) fun i _ hi => by_contra fun hne => hi (h i hne)
  have hmap : ∀ I ∈ T, multiplicity I ∈ s.piAntidiag p := by
    intro I hI
    have hsupp (i : Fin N) (h : multiplicity I i ≠ 0) : i ∈ s := by
      obtain ⟨k, hk⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact (mem_filter.mp hk).2 ▸ Fintype.mem_piFinset.mp hI k
    exact mem_piAntidiag.mpr ⟨(htotal hsupp).trans (sum_multiplicity I), hsupp⟩
  rw [← sum_fiberwise_of_maps_to' hmap (fun b => ∏ i, (b i).factorial)]
  calc
    _ ≤ ∑ _b ∈ s.piAntidiag p, p.factorial := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨htot, hsupp⟩ := mem_piAntidiag.mp hb
      have hsum : ∑ i, b i = p := (htotal hsupp).symm.trans htot
      rw [sum_const, smul_eq_mul]
      have hcard :=
        card_le_card (filter_subset_filter (fun I => multiplicity I = b) (subset_univ T))
      rw [card_multiplicity_eq_factorial hsum] at hcard
      exact (Nat.mul_le_mul_right _ hcard).trans (Nat.div_mul_le_self _ _)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_signatures_le hs)

end JabinWang
