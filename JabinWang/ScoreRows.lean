import JabinWang.TransposedMean

/-!
# Weighted rows with zero total reference mean
-/


namespace JabinWang
namespace FirstOrder

open MeasureTheory Finset

variable {d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G K M : ℝ}

/-- Only the scores, the reversed rows and one scalar mean enter the
concentration argument after transposition. The parameter M controls
the log gradient independently of the bound on the density. -/
structure ScoreRows (D : InteractionFields (Cell d) d) (r : Cell d → ℝ) (M K : ℝ) : Prop where
  probability : IsProbabilityMeasure (law r)
  score_meas : ∀ j, Measurable (score D r j)
  score_bound : ∀ j x, |score D r j x| ≤ M
  meas : ∀ k, Measurable (Function.uncurry (reversed D r k))
  bound : ∀ k x y, |reversed D r k x y| ≤ M * K
  zero : (∑ k, ∫ x, score D r (col k) x * (∫ y, reversed D r k x y ∂law r) ∂law r) = 0

namespace ScoreRows

theorem integrable (h : ScoreRows D r M K) (j) : Integrable (score D r j) (law r) := by
  haveI := h.probability
  exact Integrable.of_bound (h.score_meas j).aestronglyMeasurable _ (ae_of_all _ (h.score_bound j))

theorem weighted_meas (h : ScoreRows D r M K) (k) :
    Measurable (Function.uncurry fun x y => score D r (col k) x * reversed D r k x y) :=
  ((h.score_meas _).comp measurable_fst).mul (h.meas k)

theorem column_meas (h : ScoreRows D r M K) (k) :
    Measurable (columnMean D r k) := by
  haveI := h.probability
  exact (h.weighted_meas k).stronglyMeasurable.integral_prod_left.measurable

theorem column_bound (h : ScoreRows D r M K) (k y) :
    |columnMean D r k y| ≤ M * (M * K) := by
  haveI := h.probability
  rw [columnMean,← Real.norm_eq_abs]
  have hh (x) : ‖score D r (col k) x * reversed D r k x y‖ ≤ M * (M * K) := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (h.score_bound _ _) (h.bound k _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (h.score_bound (col k) x))
  simpa using norm_integral_le_of_norm_le_const (ae_of_all (law r) hh)

theorem column_zero (h : ScoreRows D r M K) :
    (∑ k, ∫ y, columnMean D r k y ∂law r) = 0 := by
  haveI := h.probability
  refine Eq.trans (sum_congr rfl fun k _ => ?_) h.zero
  have hi : Integrable (fun z : Cell d × Cell d =>
      score D r (col k) z.1 * reversed D r k z.1 z.2) ((law r).prod (law r)) :=
    integrable_kernel_mul ((h.integrable (col k)).comp_fst (law r))
      measurable_fst measurable_snd (h.meas k) (h.bound k)
  unfold columnMean
  rw [← integral_integral_swap hi]
  simp only [integral_const_mul]

end ScoreRows

theorem Slice.rows (h : Slice D r c G) (hv : PairMatrix D K) :
    ScoreRows D r (G / c) K := by
  haveI := h.probability
  exact ⟨h.probability,h.score_meas,h.score_bound,
    h.reversed_meas hv,h.reversed_bound hv,h.reversed_mean_zero hv h.observation⟩

end FirstOrder
end JabinWang
