import JabinWang.FrobeniusSize

/-!
# The Euclidean cost of subtracting a spatial mean
-/

namespace JabinWang

open MeasureTheory Filter Finset
open scoped RealInnerProductSpace Topology ENNReal

variable {X ι α : Type*} [MeasurableSpace X] {m : Measure X}
  {U : Ultrafilter α} {C : ℝ}

theorem square_mean_le_second_moment [IsProbabilityMeasure m] {g : X → ℝ} (h : MemLp g 2 m) :
    (∫ x, g x ∂m) ^ 2 ≤ ∫ x, g x ^ 2 ∂m := by
  let a := ∫ x, g x ∂m
  have hi := (h.integrable (by norm_num)).const_mul (2 * a)
  have hj := integrable_const (μ := m) (a ^ 2)
  have hl : ∀ x, 2 * a * g x - a ^ 2 ≤ g x ^ 2 := fun x => by
    nlinarith [sq_nonneg (g x - a)]
  refine le_trans ?_ (integral_mono (hi.sub hj) h.integrable_sq hl)
  simp only [Pi.sub_apply]
  rw [integral_sub hi hj,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  unfold a
  exact le_of_eq (by ring)

/-- The length bound after centering is independent of the number
of components. -/
theorem centered_square_bound [Fintype ι] [IsProbabilityMeasure m]
    {V : ι → X → ℝ} (hi : ∀ i, MemLp (V i) 2 m)
    (h : ∀ x, ∑ i, V i x ^ 2 ≤ C ^ 2) (x : X) :
    ∑ i, (V i x - ∫ y, V i y ∂m) ^ 2 ≤ (2 * C) ^ 2 := by
  have hp : ∑ i, (∫ y, V i y ∂m) ^ 2 ≤ C ^ 2 := by
    refine (sum_le_sum fun i _ => square_mean_le_second_moment (hi i)).trans ?_
    rw [← integral_finset_sum _ fun i _ => (hi i).integrable_sq]
    simpa using integral_mono
      (integrable_finset_sum _ fun i _ => (hi i).integrable_sq) (integrable_const _) h
  refine le_trans (b := ∑ i, (2 * V i x ^ 2 + 2 * (∫ y, V i y ∂m) ^ 2)) ?_ ?_
  · exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (V i x + ∫ y, V i y ∂m)]
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hp,h x]
end JabinWang
