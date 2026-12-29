import JabinWang.JFA.RightCount
import JabinWang.EffectiveBound
import JabinWang.RightWordEstimate
import JabinWang.Compositions

/-!
# Combinatorial estimates in Section 2 of the JFA paper

The left words are effective. Thus the compatible right words from the
Inventiones proof are exactly the admissible words in JFA Lemma 5.
-/

namespace JabinWang.JFA

open Finset

variable {N p q k : ℕ}

/-- The three inequalities of Lemma 4, including odd lengths. -/
theorem lemma4 (hp : 1 ≤ p) (hpq : p ≤ q) :
    (effective q p).card ≤ ∑ l ∈ Icc 1 (p / 2), q.choose l * l ^ p ∧
    (∑ l ∈ Icc 1 (p / 2), q.choose l * l ^ p) ≤ p / 2 * q.choose (p / 2) * (p / 2) ^ p ∧
    (↑(p / 2 * q.choose (p / 2) * (p / 2) ^ p) : ℝ) ≤
      ((p : ℝ) / 2) * Real.exp ((p : ℝ) / 2) * (q : ℝ) ^ ((p : ℝ) / 2) *
        ((p : ℝ) / 2) ^ ((p : ℝ) / 2) :=
  ⟨card_effective_le_sum q hp, sum_le_floor_bound hpq, floor_bound_le_exp hp hpq⟩

theorem effective_zero (N : ℕ) : (effective N 0).card = 1 := by
  have he : effective N 0 = univ := by
    apply eq_univ_of_forall
    intro I
    exact mem_effective.mpr fun _ => by simp [multiplicity]
  rw [he, card_univ, card_multiIndex, pow_zero]

theorem effective_one (N : ℕ) : (effective N 1).card = 0 := by
  simpa using card_effective_le_sum N (p := 1) le_rfl

/-- Lemma 5 with the sharper bound from the joint-support count.
The range 2k ≤ N suffices and the factor 2k is unnecessary. -/
theorem lemma5 {I : MultiIndex N (2*k)} (hI : I ∈ effective N (2*k))
    (hk : 1 ≤ k) (hN : 2*k ≤ N) :
    let l := (univ.image I).card
    (rightWords I).card = l^(2*k) + ∑ j ∈ Icc 2 (2*k),
      l ^ (2*k-j) * (2*k).choose j * (effective (N-l) j).card ∧
    ((rightWords I).card : ℝ) ≤ Real.exp k * 2^(2*k) * (k:ℝ)^k * (N:ℝ)^k := by
  intro l
  constructor
  · rw [right_count hI]
    let F (j : ℕ) := (2*k).choose j * (l ^ (2*k-j) * (effective (N-l) j).card)
    change ∑ j ∈ range (2*k+1), F j = _
    have hset : range (2*k+1) = insert 0 (insert 1 (Icc 2 (2*k))) := by
      ext j
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [hset, sum_insert (by simp), sum_insert (by simp)]
    have h0 : F 0 = l^(2*k) := by simp [F,effective_zero]
    have h1 : F 1 = 0 := by simp [F,effective_one]
    rw [h0,h1,zero_add]
    refine congrArg (l^(2*k) + ·) (sum_congr rfl ?_)
    intro j _
    unfold F
    ac_rfl
  · have hz : singletonCount I = 0 :=
      card_filter_eq_zero_iff.mpr fun b _ => mem_effective.mp hI b
    have h := card_rightWords_le_exp I hk hN
    rw [hz,Nat.cast_zero,zero_div,sub_zero,add_zero,Real.rpow_natCast,Real.rpow_natCast,
      mul_pow,Real.exp_one_pow] at h
    refine h.trans_eq ?_
    rw [pow_mul (2:ℝ)]
    norm_num
    ring

/-- Lemma 6. Each of the p parts is positive. -/
theorem lemma6 (hp : 1 ≤ p) (hpq : p ≤ q) :
    Nat.card (PositiveTuple q p) = (q-1).choose (p-1) :=
  card_positiveTuple hp hpq

end JabinWang.JFA
