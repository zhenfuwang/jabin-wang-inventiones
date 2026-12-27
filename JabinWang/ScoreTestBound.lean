import JabinWang.ReferenceRatios

/-!
# Pointwise control of a weighted score

For the L² time estimate in (10), the value, every component of
the derivative and its Euclidean length admit the same integrable
majorant. Its integral costs one copy of each square.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {D : Fin d → ℝ} {b M : ℝ}

theorem score_test_bound (he : Orthonormal ℝ e) (u : E)
    (hb : |b| ≤ M) (hD : ∑ j, D j ^ 2 ≤ M ^ 2) :
    let L := M ^ 2 + 1 + ‖u‖ ^ 2
    |b| ≤ L ∧ ∑ j, (⟪u, e j⟫ * b + D j) ^ 2 ≤ L ^ 2 := by
  intro L
  have hu := vector_projection_le he u
  have hb' : b ^ 2 ≤ M ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  constructor
  · exact hb.trans (by unfold L; nlinarith only [sq_nonneg (M - 1), sq_nonneg M, sq_nonneg ‖u‖])
  refine (sum_le_sum (g := fun j => 2 * (⟪u, e j⟫ ^ 2 * b ^ 2) + 2 * D j ^ 2)
    fun j _ => by nlinarith only [sq_nonneg (⟪u, e j⟫ * b - D j)]).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
  have hc := mul_le_mul hu hb' (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ 2 * (‖u‖ ^ 2 * M ^ 2) + 2 * M ^ 2 := by gcongr
    _ ≤ L ^ 2 := by
      unfold L
      nlinarith only [sq_nonneg (M ^ 2), sq_nonneg (1 + ‖u‖ ^ 2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {g : Fin d → Ω → ℝ} {L : Ω → ℝ}

theorem integrable_of_sum_sq (hi : Integrable L μ)
    (hb : ∀ᵐ z ∂μ, 0 ≤ L z ∧ ∑ j, g j z ^ 2 ≤ L z ^ 2)
    (j : Fin d) (hm : AEStronglyMeasurable (g j) μ) : Integrable (g j) μ := by
  refine hi.mono' hm (hb.mono fun z hz => ?_)
  refine le_of_sq_le_sq ?_ hz.1
  rw [Real.norm_eq_abs, sq_abs]
  exact (single_le_sum (f := fun k => g k z ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ j)).trans hz.2

end JabinWang
