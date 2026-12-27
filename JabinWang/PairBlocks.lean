import JabinWang.PairRelabel

/-!
# Counting full support contributions by binomial coefficients
-/

namespace JabinWang
open Finset

variable {N p q : ℕ}

namespace PairWord

theorem sum_by_card (f : PairWord N p → ℝ) (g : PairWord q p → ℝ)
    (he : ∀ (e : Fin q ↪ Fin N) w, f (relabel e w) = g w) :
    ∑ w : PairWord N p with (labels w).card = q, f w =
      (N.choose q : ℝ) * ∑ w : PairWord q p with labels w = univ, g w := by
  let A := univ.filter fun w : PairWord N p => (labels w).card = q
  have hm : ∀ w ∈ A, labels w ∈ powersetCard q univ :=
    fun w hw => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hw).2⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  have hc (s : Finset (Fin N)) (hs : s ∈ powersetCard q univ) :
      ∑ w ∈ A with labels w = s, f w = ∑ w : PairWord q p with labels w = univ, g w := by
    have hs' := (mem_powersetCard.mp hs).2
    rw [← sum_on_labels s hs' f g he]
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [A,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    exact fun hw => hw ▸ hs'
  rw [sum_congr rfl hc,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Once words with more than p labels vanish, all dependence on the
sample size is accounted for by the p + 1 binomial coefficients. -/
theorem sum_blocks (f : ∀ n : ℕ, PairWord n p → ℝ)
    (he : ∀ q (e : Fin q ↪ Fin N) w, f N (relabel e w) = f q w)
    (hz : ∀ w, p < (labels w).card → f N w = 0) :
    ∑ w, f N w = ∑ q ∈ range (p + 1), (N.choose q : ℝ) *
      ∑ w : PairWord q p with labels w = univ, f q w := by
  let A := univ.filter fun w : PairWord N p => (labels w).card ≤ p
  have hu : ∑ w ∈ A, f N w = ∑ w, f N w :=
    sum_filter_of_ne fun w _ hn => le_of_not_gt fun h => hn (hz w h)
  have hm : ∀ w ∈ A, (labels w).card ∈ range (p + 1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2)
  rw [← hu,← sum_fiberwise_of_maps_to (g := fun w => (labels w).card) hm]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_by_card (f N) (f q) (he q)]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [A,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
  exact fun hw => hw.le.trans (Nat.le_of_lt_succ (mem_range.mp hq))

end PairWord

end JabinWang
