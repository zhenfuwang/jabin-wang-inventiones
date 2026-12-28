import JabinWang.ScoreRows

/-!
# Both cancellations for bounded transposed rows
-/

namespace JabinWang
namespace FirstOrder

open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {M K c G s : ℝ}

/-- Scalar kernel after exchanging the two particles in the matrix term. -/
noncomputable def centered (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (x y : Cell d) : ℝ :=
  ∑ k, (score D r (col k) x * rowFluctuation (law r) (reversed D r k) x y -
    columnMean D r k y)

theorem mean_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → Cell d} (hX : Measurable X) (ν : Measure (Cell d)) [IsProbabilityMeasure ν]
    {V : Cell d → Cell d → ℝ} (hm : Measurable (Function.uncurry V)) (hb : ∀ x y, |V x y| ≤ K) :
    MemLp (fun z => ∫ y, V (X z) y ∂ν) ⊤ μ := by
  have h : Measurable (fun x => ∫ y, V x y ∂ν) :=
    hm.stronglyMeasurable.integral_prod_right.measurable
  refine memLp_top_of_bound (h.comp hX).aestronglyMeasurable K (ae_of_all _ fun z => ?_)
  simpa using norm_integral_le_of_norm_le_const (ae_of_all ν fun y =>
    (show ‖V (X z) y‖ ≤ K from hb _ _))

namespace ScoreRows

theorem reverse_row (h : ScoreRows D r M K) (k) :
    Measurable (Function.uncurry (rowFluctuation (law r) (reversed D r k))) ∧
    (∀ x y, |rowFluctuation (law r) (reversed D r k) x y| ≤ 2 * (M * K)) ∧
    (∀ x, ∫ y, rowFluctuation (law r) (reversed D r k) x y ∂law r = 0) := by
  haveI := h.probability
  exact rowFluctuation_spec (h.meas k)
    ((abs_nonneg _).trans (h.bound k 0 0)) (h.bound k)

theorem centered_meas (h : ScoreRows D r M K) :
    Measurable (Function.uncurry (centered D r)) :=
  Finset.measurable_sum univ fun k _ =>
    (((h.score_meas (col k)).comp measurable_fst).mul (h.reverse_row k).1).sub
      ((h.column_meas k).comp measurable_snd)

theorem centered_bound (h : ScoreRows D r M K) (x y : Cell d) :
    |centered D r x y| ≤ 3 * (d : ℝ) ^ 2 * (M) ^ 2 * K := by
  have he (k) : |score D r (col k) x * rowFluctuation (law r) (reversed D r k) x y -
      columnMean D r k y| ≤ M * (2 * (M * K)) + M * (M * K) := by
    refine (abs_sub _ _).trans (add_le_add ?_ (h.column_bound k y))
    rw [abs_mul]
    exact mul_le_mul (h.score_bound _ _) ((h.reverse_row k).2.1 x y)
      (abs_nonneg _) ((abs_nonneg _).trans (h.score_bound (col k) x))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => he k).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

private theorem column_centered (h : ScoreRows D r M K) (y : Cell d) :
    (∫ x, centered D r x y ∂law r) = 0 := by
  haveI := h.probability
  have ha (k) : Integrable (fun x => score D r (col k) x * reversed D r k x y) (law r) :=
    integrable_kernel_mul (h.integrable _) measurable_id
      (measurable_const (a := y)) (h.meas k) (h.bound k)
  have hb (k) : Integrable (fun x => score D r (col k) x *
      (∫ w, reversed D r k x w ∂law r)) (law r) :=
    (h.integrable _).mul_of_top_left
      (mean_memLp _ measurable_id (law r) (h.meas k) (h.bound k))
  have hi (k) : Integrable (fun x => score D r (col k) x *
      rowFluctuation (law r) (reversed D r k) x y - columnMean D r k y) (law r) := by
    simp only [rowFluctuation, mul_sub]
    exact ((ha k).sub (hb k)).sub (integrable_const _)
  unfold centered
  rw [integral_finset_sum univ (fun k _ => hi k)]
  have hz := h.zero
  refine Eq.trans (sum_congr rfl fun k _ => ?_) ((sum_neg_distrib _).trans
    (congrArg Neg.neg hz |>.trans neg_zero))
  simp only [rowFluctuation, mul_sub, columnMean]
  have hab : Integrable (fun z => score D r (col k) z * reversed D r k z y -
      score D r (col k) z * (∫ w, reversed D r k z w ∂law r)) (law r) :=
    (ha k).sub (hb k)
  rw [integral_sub hab (integrable_const _), integral_sub (ha k) (hb k),
    integral_const, measureReal_univ_eq_one, one_smul]
  ring

private theorem row_centered (h : ScoreRows D r M K) (x : Cell d) :
    (∫ y, centered D r x y ∂law r) = 0 := by
  haveI := h.probability
  have ha (k) : Integrable (fun y => score D r (col k) x *
      rowFluctuation (law r) (reversed D r k) x y) (law r) := by
    have hw := h.reverse_row k
    exact (Integrable.of_bound hw.1.of_uncurry_left.aestronglyMeasurable _
      (ae_of_all _ (hw.2.1 x))).const_mul _
  have hb (k) : Integrable (columnMean D r k) (law r) :=
    Integrable.of_bound (h.column_meas k).aestronglyMeasurable _
      (ae_of_all _ (h.column_bound k))
  unfold centered
  have hi (k) : Integrable (fun y => score D r (col k) x *
      rowFluctuation (law r) (reversed D r k) x y - columnMean D r k y) (law r) :=
    (ha k).sub (hb k)
  rw [integral_finset_sum univ (fun k _ => hi k)]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) ((sum_neg_distrib _).trans
    (congrArg Neg.neg (h.column_zero) |>.trans neg_zero))
  rw [integral_sub (ha k) (hb k), integral_const_mul, (h.reverse_row k).2.2 x, mul_zero,
    zero_sub]

theorem centered_cancellations (h : ScoreRows D r M K) :
    DoubleCentered (law r) (centered D r) :=
  ⟨h.column_centered, h.row_centered⟩

end ScoreRows
end FirstOrder
end JabinWang
