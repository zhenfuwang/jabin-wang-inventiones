import JabinWang.PairBlocks
import JabinWang.Partition
import JabinWang.MarginalDensity

/-!
# An exact polynomial formula for the interaction moments
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

noncomputable def wordIntegral (μ : Measure X) (K : X → X → ℝ) (w : PairWord N p) : ℝ :=
  ∫ x, pairProduct K w.1 w.2 x ∂Measure.pi fun _ => μ

/-- The pth power, restricted to words using every one of q labels.
The transformation is used for both the signed and absolute sums. -/
noncomputable def fullBlock (μ : Measure X) (K : X → X → ℝ) (F : ℝ → ℝ) (p q : ℕ) : ℝ :=
  ∑ w : PairWord q p with PairWord.labels w = univ, F (wordIntegral μ K w)

theorem wordIntegral_relabel (hK : Measurable (Function.uncurry K)) (e : Fin q ↪ Fin N)
    (w : PairWord q p) :
    wordIntegral μ K (PairWord.relabel e w) = wordIntegral μ K w := by
  have he := measurePreserving_projection μ e
  have ht := (measurable_pairProduct hK w.1 w.2).aestronglyMeasurable
    (μ := (Measure.pi fun _ : Fin N => μ).map (fun x => x ∘ e))
  have hv := integral_map he.measurable.aemeasurable ht
  rw [he.map_eq] at hv
  exact hv.symm

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem wordIntegral_blocks (N p : ℕ) {F : ℝ → ℝ} (hF : F 0 = 0) :
    ∑ w : PairWord N p, F (wordIntegral μ K w) =
      ∑ q ∈ range (p + 1), (N.choose q : ℝ) * fullBlock μ K F p q := by
  refine PairWord.sum_blocks (fun _ w => F (wordIntegral μ K w))
    (fun _ e w => congrArg F (wordIntegral_relabel hK e w)) ?_
  intro w hw
  have hbad : ¬ Compatible w.1 w.2 := fun h => hw.not_ge h.support_card_le
  dsimp only [wordIntegral]
  rw [integral_pairProduct_zero hc (integrable_pairProduct hK hg hb
    (hlp.integrable_pow hg) w.1 w.2) hbad,hF]

/-- The coefficient of the qth binomial polynomial is an integral over
q independent samples, independent of the original number of particles. -/
theorem integral_pairSum_pow_blocks (N p : ℕ) :
    (∫ x : Fin N → X, pairSum K x ^ p ∂Measure.pi fun _ => μ) =
      ∑ q ∈ range (p + 1), (N.choose q : ℝ) * fullBlock μ K id p q := by
  simp_rw [pairSum_pow]
  rw [integral_finset_sum _ (fun w _ => integrable_pairProduct hK hg hb
    (hlp.integrable_pow hg) w.1 w.2)]
  exact wordIntegral_blocks hK hc hg hb hlp N p (F := id) rfl

theorem fullBlock_total_le (hB : 0 ≤ B) (N p : ℕ) :
    ∑ q ∈ range (p + 1), (N.choose q : ℝ) * fullBlock μ K abs p q ≤
      (N : ℝ) ^ p * p.factorial * (4 * Real.exp 1 ^ 2 * B) ^ p := by
  rw [← wordIntegral_blocks hK hc hg hb hlp N p abs_zero]
  have he : (∑ w ∈ compatiblePairs N p, |wordIntegral μ K w|) =
      ∑ w : PairWord N p, |wordIntegral μ K w| := by
    refine sum_subset (subset_univ _) ?_
    rintro ⟨I,J⟩ _ hbad
    rw [wordIntegral,integral_pairProduct_zero hc
      (integrable_pairProduct hK hg hb (hlp.integrable_pow hg) I J) (mt mem_compatiblePairs.mpr hbad),
      abs_zero]
  rw [← he]
  calc
    _ ≤ (Real.exp 1 * B) ^ p * (pairWeight N p : ℝ) := by
      rw [pairWeight,Nat.cast_sum,mul_sum]
      exact sum_le_sum fun w _ => abs_integral_pairProduct_le hK hg hb (hlp.integrable_pow hg)
        (hlp.integral_pow_le hg hB) w.1 w.2
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (pairWeight_real_le N p) (by positivity :
        0 ≤ (Real.exp 1 * B) ^ p)).trans_eq ?_
      simp only [sq,mul_pow]
      ring

end JabinWang
