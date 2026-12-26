import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The even-moment reduction in Section 5

The observable in Theorem 4 may have either sign. The power series for
`cosh` has nonnegative terms and `exp y ≤ 2 * cosh y` for every real `y`.
-/

namespace JabinWang
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {r : ℝ}

/-- Equation (56). Summability of the normalized even moments justifies
integrating the series and implies integrability of the exponential. -/
theorem integral_exp_le_even_series (hf : Measurable f)
    (hint : ∀ k : ℕ, Integrable (fun x => f x ^ (2 * k)) μ)
    (hs : Summable fun k : ℕ => (∫ x, f x ^ (2 * k) ∂μ) / (2 * k).factorial) :
    Integrable (fun x => Real.exp (f x)) μ ∧
      (∫ x, Real.exp (f x) ∂μ) ≤
        2 * ∑' k : ℕ, (∫ x, f x ^ (2 * k) ∂μ) / (2 * k).factorial := by
  let F (k : ℕ) (x : Ω) := f x ^ (2 * k) / (2 * k).factorial
  have hF (k : ℕ) : Integrable (F k) μ := (hint k).div_const _
  have hnorm (k : ℕ) (x : Ω) : ‖F k x‖ = F k x :=
    Real.norm_of_nonneg (div_nonneg ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _))
  have hsum : Summable fun k => ∫ x, ‖F k x‖ ∂μ := by
    simpa only [hnorm, F, integral_div] using hs
  have hc : HasSum (fun k : ℕ => (∫ x, f x ^ (2 * k) ∂μ) / (2 * k).factorial)
      (∫ x, Real.cosh (f x) ∂μ) := by
    simpa only [F, integral_div, Real.cosh_eq_tsum] using
      hasSum_integral_of_summable_integral_norm hF hsum
  have hi : Integrable (fun x => Real.cosh (f x)) μ := by
    -- The constant term has integral one, so the integral of cosh cannot vanish.
    apply Integrable.of_integral_ne_zero
    rw [← hc.tsum_eq]
    exact (hs.tsum_pos (fun k => div_nonneg
      (integral_nonneg fun x => (even_two_mul k).pow_nonneg (f x)) (Nat.cast_nonneg _))
      0 (by simp)).ne'
  have hdom (x : Ω) : Real.exp (f x) ≤ 2 * Real.cosh (f x) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have he : Integrable (fun x => Real.exp (f x)) μ := by
    refine (hi.const_mul 2).mono' hf.exp.aestronglyMeasurable (ae_of_all μ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hdom x
  refine ⟨he, ?_⟩
  rw [hc.tsum_eq, ← integral_const_mul]
  exact integral_mono he (hi.const_mul 2) hdom

/-- A geometric majorant of the even moments gives the bound in Theorem 4. -/
theorem integral_exp_le_of_even_moments (hf : Measurable f) (hr0 : 0 ≤ r) (hr : r < 1)
    (hint : ∀ k : ℕ, Integrable (fun x => f x ^ (2 * k)) μ)
    (hm : ∀ k : ℕ, (∫ x, f x ^ (2 * k) ∂μ) / (2 * k).factorial ≤ r ^ k) :
    Integrable (fun x => Real.exp (f x)) μ ∧ (∫ x, Real.exp (f x) ∂μ) ≤ 2 / (1 - r) := by
  have hg := hasSum_geometric_of_lt_one hr0 hr
  have hnonneg (k : ℕ) : 0 ≤ (∫ x, f x ^ (2 * k) ∂μ) / (2 * k).factorial :=
    div_nonneg (integral_nonneg fun x => (even_two_mul k).pow_nonneg (f x)) (Nat.cast_nonneg _)
  have hs := Summable.of_nonneg_of_le hnonneg hm hg.summable
  obtain ⟨hi, he⟩ := integral_exp_le_even_series hf hint hs
  refine ⟨hi, he.trans ?_⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hasSum_le hm hs.hasSum hg) (by norm_num)

end JabinWang
