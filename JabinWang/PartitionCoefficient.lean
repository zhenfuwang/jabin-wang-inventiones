import JabinWang.WordIntegral
import JabinWang.SupportScale

/-!
# The leading coefficient and a uniform error at each Taylor order
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

noncomputable def blockCoefficient (μ : Measure X) (K : X → X → ℝ) (p q : ℕ) : ℝ :=
  fullBlock μ K id p q / p.factorial

/-- The second factorial removes the ordering of the p distinct labels. -/
noncomputable def partitionCoefficient (μ : Measure X) (K : X → X → ℝ) (p : ℕ) : ℝ :=
  blockCoefficient μ K p p / p.factorial

theorem partitionCoefficient_formula (μ : Measure X) (K : X → X → ℝ) (p : ℕ) :
    partitionCoefficient μ K p =
      (∑ w : PairWord p p with PairWord.labels w = univ, wordIntegral μ K w) /
        (p.factorial : ℝ) ^ 2 := by
  rw [partitionCoefficient,blockCoefficient,← div_mul_eq_div_div,sq]
  rfl

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem meanInteraction_blocks (N p : ℕ) :
    (∫ x : Fin N → X, meanInteraction K x ^ p ∂Measure.pi fun _ => μ) / p.factorial =
      supportSum N p (blockCoefficient μ K p) := by
  simp only [meanInteraction,div_pow,integral_div]
  rw [integral_pairSum_pow_blocks hK hc hg hb hlp,Finset.sum_div,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [blockCoefficient,binomialScale,div_mul_div_comm,div_mul_eq_div_div]

theorem blockCoefficient_bound (hB : 0 ≤ B) (p N : ℕ) (hN : 0 < N) :
    supportSum N p (fun q => |blockCoefficient μ K p q|) ≤ (4 * Real.exp 1 ^ 2 * B) ^ p := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr p.factorial_pos
  calc
    _ ≤ (∑ q ∈ range (p + 1), (N.choose q : ℝ) * fullBlock μ K abs p q) /
        ((N : ℝ) ^ p * p.factorial) := by
      rw [Finset.sum_div]
      refine sum_le_sum fun q _ => ?_
      dsimp only
      rw [blockCoefficient,abs_div,abs_of_pos hf,binomialScale,div_mul_div_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      ((fullBlock_total_le hK hc hg hb hlp hB N p).trans_eq (mul_comm _ _))

theorem partitionCoefficient_le (hB : 0 ≤ B) (p : ℕ) :
    |partitionCoefficient μ K p| ≤ 2 * (4 * Real.exp 1 ^ 2 * B) ^ p :=
  leading_le (blockCoefficient_bound hK hc hg hb hlp hB p)

/-- The rate holds for every Taylor order, including orders greater
than the number of particles. -/
theorem partitionCoefficient_error (hB : 0 ≤ B) (hN : 0 < N) (p : ℕ) :
    N * |(∫ x : Fin N → X, meanInteraction K x ^ p ∂Measure.pi fun _ => μ) /
      p.factorial - partitionCoefficient μ K p| ≤
        (6 * (p : ℝ) ^ 2 + 2) * (4 * Real.exp 1 ^ 2 * B) ^ p := by
  rw [meanInteraction_blocks hK hc hg hb hlp]
  exact supportSum_error hN (blockCoefficient_bound hK hc hg hb hlp hB p)

end JabinWang
