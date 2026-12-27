import JabinWang.PairSymmetry

/-!
# The entropy cost of the symmetrized pair observable

After cancellation the transpose contributes a column integral. Its
absolute value is bounded by the first moment of the original row
envelope. This avoids any pointwise bound on the transposed row.
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {V : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N : ℕ} {f : (Fin N → X) → ℝ}

theorem LpGrowth.first_moment (h : LpGrowth μ g B) :
    Integrable g μ ∧ (∫ x, ‖g x‖ ∂μ) ≤ B := by
  obtain ⟨hm, he⟩ := h 1 le_rfl
  simp only [Nat.cast_one, one_mul] at hm he
  have hi := hm.integrable le_rfl
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable] at he
  exact ⟨hi, he⟩

theorem ColumnCancellation.sym_row_bound (h : ColumnCancellation μ V)
    (hb : ∀ᵐ x ∂μ, ∀ z, |symPair V x z| ≤ g x) (hlp : LpGrowth μ g B) :
    ∀ᵐ x ∂μ, ∀ z, |symPair (rowFluctuation μ V) x z| ≤ 2 * g x + B := by
  have ht (z) : |∫ y, symPair V y z ∂μ| ≤ B := by
    rw [← norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le hlp.first_moment.1.norm ?_)
      hlp.first_moment.2
    filter_upwards [hb] with y hy
    exact (hy z).trans (le_abs_self _)
  filter_upwards [hb] with x hx
  have hr : |∫ y, symPair V x y ∂μ| ≤ g x := by
    rw [← norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := symPair V x)
      (C := g x) (ae_of_all _ hx)
  intro z
  rw [h.center_sym_eq, two_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hx z) hr)) (ht z))

theorem ColumnCancellation.sym_entropy (h : ColumnCancellation μ V)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N)
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ z, |symPair V x z| ≤ g x)
    (hlp : LpGrowth μ g B) (hB : 0 ≤ B) :
    |pairAverage μ f (rowFluctuation μ V)| ≤ 48 * exp 1 ^ 2 * B *
      (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / (N : ℝ)) := by
  rw [← pairAverage_symPair]
  have h₁ := abs_pairAverage_le_of_growth hf hN (measurable_symPair h.measurable_row)
    h.sym_centered (fun x => add_nonneg (mul_nonneg zero_le_two (hg x)) hB)
    (h.sym_row_bound hb hlp) ((hlp.const_mul zero_le_two).add_const hB) (by positivity)
  refine h₁.trans ?_
  have hh := hf.normalizedEntropy_nonneg N
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg (exp 1)) hB) hh
  simp only [div_eq_mul_inv]
  linarith only [hpos]

theorem ColumnCancellation.direct_entropy (h : ColumnCancellation μ V)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N)
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ z, |V x z| ≤ g x)
    (hlp : LpGrowth μ g B) (hB : 0 ≤ B) :
    |pairAverage μ f (rowFluctuation μ V)| ≤ 32 * exp 1 ^ 2 * B *
      (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / (N : ℝ)) := by
  have ht : ∀ᵐ x ∂μ, ∀ z, |rowFluctuation μ V x z| ≤ 2 * g x := by
    filter_upwards [hb] with x hx
    have hr : |∫ y, V x y ∂μ| ≤ g x := by
      rw [← norm_eq_abs]
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := V x) (C := g x)
        (ae_of_all _ hx)
    intro z
    rw [rowFluctuation, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hx z) hr)
  have h₁ := abs_pairAverage_le_of_growth hf hN h.measurable_row h.centered
    (fun x => mul_nonneg zero_le_two (hg x)) ht (hlp.const_mul zero_le_two) (by positivity)
  refine h₁.trans ?_
  have hh := hf.normalizedEntropy_nonneg N
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg (exp 1)) hB) hh
  simp only [div_eq_mul_inv]
  linarith only [hpos]

end JabinWang
