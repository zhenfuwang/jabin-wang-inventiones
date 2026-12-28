import JabinWang.ReducedSignature
import JabinWang.RightWordEstimate
import JabinWang.DoubleCancellation

/-!
# Lemmas 10 and 11 with the right index set of Section 5.2
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

open MeasureTheory

/-- The set J_{m,n} of Section 5.2.2. Labels in [0,m) must occur.
Labels in [m+n,N) cannot occur exactly once. -/
def rightBlock (N p m n : ℕ) : Finset (MultiIndex N p) :=
  univ.filter fun J => (∀ b : Fin N, b.val < m → 1 ≤ multiplicity J b) ∧
    (∀ b : Fin N, m + n ≤ b.val → multiplicity J b ≠ 1)

theorem Reduced.rightBlock_eq (h : Reduced I) :
    rightBlock N p (singletonCount I) (repeatedCount I) = rightWords I := by
  ext J
  simp only [rightBlock, mem_filter, mem_univ, true_and, mem_rightWords, compatible_iff,
    h.singleton, h.unused]

/-- Lemma 10 for a reduced left word. The hypotheses allow any
probability law and any length, including a word of odd length. -/
theorem lemma10 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : X → X → ℝ} (hI : Reduced I)
    (hJ : J ∉ rightBlock N p (singletonCount I) (repeatedCount I))
    (hc : DoubleCentered μ φ) (hi : Integrable (pairProduct φ I J) (Measure.pi fun _ => μ)) :
    (∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ)) = 0 := by
  rw [hI.rightBlock_eq,mem_rightWords] at hJ
  exact integral_pairProduct_zero hc hi hJ

/-- Lemma 11 in the range used for Proposition 5, with a smaller
constant and the weaker size requirement 2 k ≤ N. -/
theorem lemma11 {k : ℕ} {I : MultiIndex N (2*k)} (hI : Reduced I)
    (hk : 1 ≤ k) (hkN : 2*k ≤ N) :
    ((rightBlock N (2*k) (singletonCount I) (repeatedCount I)).card : ℝ) ≤
      (4 * Real.exp 1) ^ k * (N : ℝ) ^ ((k : ℝ) - (singletonCount I : ℝ) / 2) *
        (k : ℝ) ^ ((k : ℝ) + (singletonCount I : ℝ) / 2) := by
  rw [hI.rightBlock_eq]
  exact card_rightWords_le_exp I hk hkN

theorem compatible_permute (σ : Equiv.Perm (Fin N)) (I J : MultiIndex N p) :
    Compatible (σ ∘ I) (σ ∘ J) ↔ Compatible I J := by
  simp only [Compatible,multiplicity_permute]
  constructor
  · intro h b
    simpa only [σ.symm_apply_apply] using h (σ b)
  exact fun h b => h (σ.symm b)

/-- A choice-free version of the right-word criterion. It applies for
every sorting permutation, so permutations inside tied blocks have no
effect on the zero test. -/
theorem reduced_compatible (σ : Equiv.Perm (Fin N)) (hr : Reduced (σ ∘ I)) :
    σ ∘ J ∈ rightBlock N p (singletonCount I) (repeatedCount I) ↔ Compatible I J := by
  have he := hr.rightBlock_eq
  rw [singletonCount_permute,repeatedCount_permute] at he
  rw [he,mem_rightWords,compatible_permute]

end JabinWang
