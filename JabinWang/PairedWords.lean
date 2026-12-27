import JabinWang.PartitionCoefficient

/-!
# Labelled pairings in the limiting series for equation (27)
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

/-- A pairing records which two of the 2p endpoints have the same
label. A loop pairs the two ends of one interaction. -/
def pairedWords (p : ℕ) : Finset (PairWord p p) :=
  univ.filter fun w => ∀ i, multiplicity w.1 i + multiplicity w.2 i = 2

theorem mem_pairedWords {w : PairWord p p} :
    w ∈ pairedWords p ↔ PairWord.labels w = univ ∧ Compatible w.1 w.2 := by
  rw [pairedWords,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro h
    constructor
    · apply eq_univ_iff_forall.mpr
      intro i
      rw [PairWord.labels,mem_union,mem_image_iff_multiplicity_pos,mem_image_iff_multiplicity_pos]
      specialize h i
      omega
    · intro i
      rw [h i]
      decide
  · rintro ⟨h,hc⟩ i
    have hl (j : Fin p) (_ : j ∈ univ) : 2 ≤ multiplicity w.1 j + multiplicity w.2 j := by
      have hj : j ∈ PairWord.labels w := h.symm ▸ mem_univ j
      rw [PairWord.labels,mem_union,mem_image_iff_multiplicity_pos,mem_image_iff_multiplicity_pos]
        at hj
      specialize hc j
      omega
    have he : (∑ _ : Fin p, 2) = ∑ j, (multiplicity w.1 j + multiplicity w.2 j) := by
      rw [sum_add_distrib,sum_multiplicity,sum_multiplicity]
      simp [mul_two]
    exact ((sum_eq_sum_iff_of_le hl).mp he i (mem_univ _)).symm

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem partitionCoefficient_pairings (p : ℕ) :
    partitionCoefficient μ K p =
      (∑ w ∈ pairedWords p, wordIntegral μ K w) / (p.factorial : ℝ) ^ 2 := by
  rw [partitionCoefficient_formula]
  congr 1
  symm
  refine sum_subset (fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_pairedWords.mp hw).1⟩) ?_
  intro w hw hn
  exact integral_pairProduct_zero hc (integrable_pairProduct hK hg hb
    (hlp.integrable_pow hg) w.1 w.2) (fun h => hn (mem_pairedWords.mpr ⟨(mem_filter.mp hw).2,h⟩))

end JabinWang
