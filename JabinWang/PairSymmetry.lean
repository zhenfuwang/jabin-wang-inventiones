import JabinWang.TensorKernel

/-!
# Symmetry and the cancellations in Section 2.7

A vanishing first-variable average suffices for double cancellation
after row centering. Symmetrizing the centered observable does not
change its empirical sum, even for a law without permutation symmetry.
The diagonal is included throughout this calculation.
-/

namespace JabinWang
open MeasureTheory Finset

variable {X : Type*} {N : ℕ}

/-- Arithmetic mean of a pair function and its transpose. -/
noncomputable def symPair (V : X → X → ℝ) (x y : X) := (V x y + V y x) / 2

theorem symPair_comm (V : X → X → ℝ) (x y : X) : symPair V x y = symPair V y x := by
  rw [symPair, symPair, add_comm]

theorem pairSum_symPair (V : X → X → ℝ) (x : Fin N → X) :
    pairSum (symPair V) x = pairSum V x := by
  unfold pairSum symPair
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => V (x j) (x i))]
  ring

variable [MeasurableSpace X] {μ : Measure X} {V : X → X → ℝ}

theorem pairAverage_symPair (μ : Measure X) (f : (Fin N → X) → ℝ) (V : X → X → ℝ) :
    pairAverage μ f (symPair V) = pairAverage μ f V := by
  simp only [pairAverage, meanInteraction, pairSum_symPair]

theorem measurable_symPair (hm : Measurable (Function.uncurry V)) :
    Measurable (Function.uncurry (symPair V)) :=
  (hm.add (hm.comp measurable_swap)).div_const _

/-- The uncentered velocity and divergence combination has zero
column mean by spatial integration by parts. -/
structure ColumnCancellation (μ : Measure X) (V : X → X → ℝ) : Prop where
  measurable : Measurable (Function.uncurry V)
  integrable : Integrable (Function.uncurry V) (μ.prod μ)
  rows : ∀ x, Integrable (V x) μ
  columns : ∀ z, Integrable (fun x => V x z) μ
  zero : ∀ z, (∫ x, V x z ∂μ) = 0

namespace ColumnCancellation
variable [IsProbabilityMeasure μ]

theorem row_mean (h : ColumnCancellation μ V) :
    (∫ x, (∫ z, V x z ∂μ) ∂μ) = 0 := by
  have he := integral_integral_swap (f := V) h.integrable
  rw [he]
  simp only [h.zero, integral_zero]

theorem measurable_row (h : ColumnCancellation μ V) :
    Measurable (Function.uncurry (rowFluctuation μ V)) :=
  h.measurable.sub (h.measurable.stronglyMeasurable.integral_prod_right.measurable.comp
    measurable_fst)

theorem integrable_row (h : ColumnCancellation μ V) (x : X) :
    Integrable (rowFluctuation μ V x) μ :=
  (h.rows x).sub (integrable_const _)

theorem integrable_col (h : ColumnCancellation μ V) (z : X) :
    Integrable (fun x => rowFluctuation μ V x z) μ :=
  (h.columns z).sub h.integrable.integral_prod_left

theorem centered (h : ColumnCancellation μ V) : DoubleCentered μ (rowFluctuation μ V) := by
  constructor
  · intro z
    unfold rowFluctuation
    rw [integral_sub (h.columns z) (show Integrable (fun x => ∫ z, V x z ∂μ) μ from h.integrable.integral_prod_left),
      h.zero, h.row_mean, sub_zero]
  · intro x
    unfold rowFluctuation
    rw [integral_sub (h.rows x) (integrable_const _)]
    simp

theorem sym_centered (h : ColumnCancellation μ V) :
    DoubleCentered μ (symPair (rowFluctuation μ V)) := by
  have he (x) : (∫ z, symPair (rowFluctuation μ V) x z ∂μ) = 0 := by
    unfold symPair
    rw [integral_div, integral_add (h.integrable_row x) (h.integrable_col x),
      h.centered.1, h.centered.2, add_zero, zero_div]
  refine ⟨fun z => ?_, he⟩
  simp_rw [symPair_comm _ _ z]
  exact he z

omit [IsProbabilityMeasure μ] in
theorem row_as_sym (h : ColumnCancellation μ V) (z : X) :
    (∫ x, V z x ∂μ) = 2 * ∫ x, symPair V x z ∂μ := by
  unfold symPair
  rw [integral_div, integral_add (h.columns z) (h.rows z), h.zero]
  ring

omit [IsProbabilityMeasure μ] in
theorem center_sym_eq (h : ColumnCancellation μ V) (x z : X) :
    symPair (rowFluctuation μ V) x z =
      symPair V x z - (∫ y, symPair V x y ∂μ) - ∫ y, symPair V y z ∂μ := by
  have he : (∫ y, symPair V x y ∂μ) = ∫ y, symPair V y x ∂μ :=
    integral_congr_ae (ae_of_all _ (symPair_comm V x))
  rw [he]
  unfold symPair rowFluctuation
  rw [h.row_as_sym x, h.row_as_sym z]
  unfold symPair
  ring

end ColumnCancellation
end JabinWang
