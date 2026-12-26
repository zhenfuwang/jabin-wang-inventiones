import JabinWang.PairIndex

/-!
# Centering the interaction kernels

For a scalar component of a kernel, subtract the mean over its second
argument as in (33) and (39). A weighted difference of two such fluctuations
also satisfies the first cancellation in (35) when the column integrals agree.
-/

namespace JabinWang
open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Subtract the row average. For a translation kernel this average is a convolution. -/
noncomputable def rowFluctuation (μ : Measure X) (V : X → X → ℝ) (z y : X) : ℝ :=
  V z y - ∫ w, V z w ∂μ

variable {μ : Measure X} [IsProbabilityMeasure μ] {V W : X → X → ℝ} {B C : ℝ}

private theorem integrable_of_abs_bound {f : X → ℝ} (hf : Measurable f)
    (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) : Integrable f μ := by
  refine (integrable_const B).mono hf.aestronglyMeasurable (ae_of_all μ fun x => ?_)
  rw [Real.norm_of_nonneg hB, Real.norm_eq_abs]
  exact hb x

/-- Row centering preserves measurability, costs at most a factor of two
in the uniform bound and makes every row integral vanish. -/
theorem rowFluctuation_spec (hV : Measurable (Function.uncurry V)) (hB : 0 ≤ B)
    (hb : ∀ z y, |V z y| ≤ B) :
    Measurable (Function.uncurry (rowFluctuation μ V)) ∧
      (∀ z y, |rowFluctuation μ V z y| ≤ 2 * B) ∧
      (∀ z, ∫ y, rowFluctuation μ V z y ∂μ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (fun z => ∫ w, V z w ∂μ) :=
      hV.stronglyMeasurable.integral_prod_right.measurable
    exact hV.sub (hm.comp measurable_fst)
  · intro z y
    have hm : |∫ w, V z w ∂μ| ≤ B := by
      have hnorm (w : X) : ‖V z w‖ ≤ B := by simpa only [Real.norm_eq_abs] using hb z w
      simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hnorm)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb z y) hm)
  · intro z
    have hi : Integrable (V z) μ := integrable_of_abs_bound hV.of_uncurry_left hB (hb z)
    unfold rowFluctuation
    rw [integral_sub hi (integrable_const _)]
    simp

/-- The scalar cancellation in (35). The column identity is the input
from integration by parts. The weight may depend on the first variable. -/
theorem doubleCentered_rowFluctuation_sub {a : X → ℝ}
    (hV : Measurable (Function.uncurry V)) (hB : 0 ≤ B) (hb : ∀ z y, |V z y| ≤ B)
    (hW : Measurable (Function.uncurry W)) (hC : 0 ≤ C) (hc : ∀ z y, |W z y| ≤ C)
    (ha : Integrable a μ)
    (hcol : ∀ y, (∫ z, rowFluctuation μ V z y * a z ∂μ) =
      ∫ z, rowFluctuation μ W z y ∂μ) :
    DoubleCentered μ (fun z y => rowFluctuation μ V z y * a z - rowFluctuation μ W z y) := by
  obtain ⟨hVm, hVb, hVz⟩ := rowFluctuation_spec (μ := μ) hV hB hb
  obtain ⟨hWm, hWb, hWz⟩ := rowFluctuation_spec (μ := μ) hW hC hc
  constructor
  · intro y
    have hi : Integrable (fun z => rowFluctuation μ V z y * a z) μ := by
      refine ha.bdd_mul hVm.of_uncurry_right.aestronglyMeasurable ⟨2 * B, fun z => ?_⟩
      simpa only [Real.norm_eq_abs] using hVb z y
    have hj : Integrable (fun z => rowFluctuation μ W z y) μ :=
      integrable_of_abs_bound hWm.of_uncurry_right (by positivity) (fun z => hWb z y)
    rw [integral_sub hi hj, hcol, sub_self]
  · intro z
    have hi : Integrable (rowFluctuation μ V z) μ :=
      integrable_of_abs_bound hVm.of_uncurry_left (by positivity) (hVb z)
    have hj : Integrable (rowFluctuation μ W z) μ :=
      integrable_of_abs_bound hWm.of_uncurry_left (by positivity) (hWb z)
    rw [integral_sub (hi.mul_const _) hj, integral_mul_const, hVz, hWz, zero_mul, sub_self]

end JabinWang
