import JabinWang.TransposedMean

/-!
# A bounded doubly centered interaction

The transposed score fluctuation leaves a scalar interaction. Centering
its first factor row by row and subtracting the column means gives both
cancellations. The uniform bound involves only the first derivatives.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset

variable {d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G K : ℝ}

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

namespace Slice

theorem reverse_row (h : Slice D r c G) (hv : PairMatrix D K) (k) :
    Measurable (Function.uncurry (rowFluctuation (law r) (reversed D r k))) ∧
    (∀ x y, |rowFluctuation (law r) (reversed D r k) x y| ≤ 2 * (G / c * K)) ∧
    (∀ x, ∫ y, rowFluctuation (law r) (reversed D r k) x y ∂law r = 0) := by
  haveI := h.probability
  exact rowFluctuation_spec (h.reversed_meas hv k)
    ((abs_nonneg _).trans (h.reversed_bound hv k 0 0)) (h.reversed_bound hv k)

theorem centered_meas (h : Slice D r c G) (hv : PairMatrix D K) :
    Measurable (Function.uncurry (centered D r)) :=
  Finset.measurable_sum univ fun k _ =>
    (((h.score_meas (col k)).comp measurable_fst).mul (h.reverse_row hv k).1).sub
      ((h.columnMean_meas hv k).comp measurable_snd)

theorem centered_bound (h : Slice D r c G) (hv : PairMatrix D K) (x y : Cell d) :
    |centered D r x y| ≤ 3 * (d : ℝ) ^ 2 * (G / c) ^ 2 * K := by
  have he (k) : |score D r (col k) x * rowFluctuation (law r) (reversed D r k) x y -
      columnMean D r k y| ≤ G / c * (2 * (G / c * K)) + G / c * (G / c * K) := by
    refine (abs_sub _ _).trans (add_le_add ?_ (h.columnMean_bound hv k y))
    rw [abs_mul]
    exact mul_le_mul (h.score_bound _ _) ((h.reverse_row hv k).2.1 x y)
      (abs_nonneg _) ((abs_nonneg _).trans (h.score_bound (col k) x))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => he k).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

private theorem column_centered (h : Slice D r c G) (hv : PairMatrix D K) (y : Cell d) :
    (∫ x, centered D r x y ∂law r) = 0 := by
  haveI := h.probability
  have ha (k) : Integrable (fun x => score D r (col k) x * reversed D r k x y) (law r) :=
    integrable_kernel_mul (h.observation.integrable _) measurable_id
      (measurable_const (a := y)) (h.reversed_meas hv k) (h.reversed_bound hv k)
  have hb (k) : Integrable (fun x => score D r (col k) x *
      (∫ w, reversed D r k x w ∂law r)) (law r) :=
    (h.observation.integrable _).mul_of_top_left
      (mean_memLp _ measurable_id (law r) (h.reversed_meas hv k) (h.reversed_bound hv k))
  have hi (k) : Integrable (fun x => score D r (col k) x *
      rowFluctuation (law r) (reversed D r k) x y - columnMean D r k y) (law r) := by
    simp only [rowFluctuation, mul_sub]
    exact ((ha k).sub (hb k)).sub (integrable_const _)
  unfold centered
  rw [integral_finset_sum univ (fun k _ => hi k)]
  have hz := h.reversed_mean_zero hv h.observation
  refine Eq.trans (sum_congr rfl fun k _ => ?_) ((sum_neg_distrib _).trans
    (congrArg Neg.neg hz |>.trans neg_zero))
  simp only [id_eq, rowFluctuation, mul_sub, columnMean]
  have hab : Integrable (fun z => score D r (col k) z * reversed D r k z y -
      score D r (col k) z * (∫ w, reversed D r k z w ∂law r)) (law r) :=
    (ha k).sub (hb k)
  rw [integral_sub hab (integrable_const _), integral_sub (ha k) (hb k),
    integral_const, measureReal_univ_eq_one, one_smul]
  ring

private theorem row_centered (h : Slice D r c G) (hv : PairMatrix D K) (x : Cell d) :
    (∫ y, centered D r x y ∂law r) = 0 := by
  haveI := h.probability
  have ha (k) : Integrable (fun y => score D r (col k) x *
      rowFluctuation (law r) (reversed D r k) x y) (law r) := by
    have hw := h.reverse_row hv k
    exact (Integrable.of_bound hw.1.of_uncurry_left.aestronglyMeasurable _
      (ae_of_all _ (hw.2.1 x))).const_mul _
  have hb (k) : Integrable (columnMean D r k) (law r) :=
    Integrable.of_bound (h.columnMean_meas hv k).aestronglyMeasurable _
      (ae_of_all _ (h.columnMean_bound hv k))
  unfold centered
  have hi (k) : Integrable (fun y => score D r (col k) x *
      rowFluctuation (law r) (reversed D r k) x y - columnMean D r k y) (law r) :=
    (ha k).sub (hb k)
  rw [integral_finset_sum univ (fun k _ => hi k)]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) ((sum_neg_distrib _).trans
    (congrArg Neg.neg (h.columnMean_zero hv) |>.trans neg_zero))
  rw [integral_sub (ha k) (hb k), integral_const_mul, (h.reverse_row hv k).2.2 x, mul_zero,
    zero_sub]

theorem centered_cancellations (h : Slice D r c G) (hv : PairMatrix D K) :
    DoubleCentered (law r) (centered D r) :=
  ⟨h.column_centered hv, h.row_centered hv⟩

end Slice
end JabinWang.FirstOrder
