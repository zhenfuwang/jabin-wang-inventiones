import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential moments from a geometric bound

For a nonnegative observable, the integrals of the norms of the Taylor terms
are the normalized moments. A geometric bound on these moments justifies
integrating the exponential series term by term.
-/

namespace JabinWang

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {r : ℝ}

/-- An absolutely summable family of normalized moments gives the exponential integral. -/
theorem hasSum_integral_exp_of_moments (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hint : ∀ k : ℕ, HasFiniteIntegral (fun x => f x ^ k) μ)
    (hs : Summable fun k : ℕ => (∫ x, f x ^ k ∂μ) / k.factorial) :
    HasSum (fun k : ℕ => (∫ x, f x ^ k ∂μ) / k.factorial) (∫ x, Real.exp (f x) ∂μ) := by
  let F (k : ℕ) (x : Ω) := f x ^ k / k.factorial
  have hF (k : ℕ) : Integrable (F k) μ := by
    have hi : Integrable (fun x => f x ^ k) μ :=
      ⟨(hf.pow_const k).aestronglyMeasurable, hint k⟩
    exact hi.div_const _
  have hnorm (k : ℕ) (x : Ω) : ‖F k x‖ = F k x :=
    Real.norm_of_nonneg (div_nonneg (pow_nonneg (hf0 x) k) (Nat.cast_nonneg _))
  have hsum : Summable fun k => ∫ x, ‖F k x‖ ∂μ := by
    simpa only [hnorm, F, integral_div] using hs
  have h := hasSum_integral_of_summable_integral_norm hF hsum
  simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, F, integral_div] using h

variable [IsProbabilityMeasure μ] (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
  (hr0 : 0 ≤ r) (hr : r < 1) (hint : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ)
  (hm : ∀ k : ℕ, (∫ x, f x ^ k ∂μ) / k.factorial ≤ r ^ k)

include hf hf0 hr0 hr hint hm

/-- The geometric bound implies both integrability and the quantitative estimate. -/
theorem integrable_exp_and_integral_le_of_moments :
    Integrable (fun x => Real.exp (f x)) μ ∧ (∫ x, Real.exp (f x) ∂μ) ≤ (1 - r)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hr0 hr
  have hnonneg (k : ℕ) : 0 ≤ (∫ x, f x ^ k ∂μ) / k.factorial :=
    div_nonneg (integral_nonneg fun x => pow_nonneg (hf0 x) k) (Nat.cast_nonneg _)
  have hs := Summable.of_nonneg_of_le hnonneg hm hg.summable
  have he := hasSum_integral_exp_of_moments hf hf0 (fun k => (hint k).2) hs
  refine ⟨Integrable.of_integral_ne_zero ?_, hasSum_le hm he hg⟩
  -- The constant term equals one, so the integral cannot vanish.
  rw [← he.tsum_eq]
  exact (hs.tsum_pos hnonneg 0 (by simp)).ne'

/-- Bound the exponential integral by summing the geometric series. -/
theorem integral_exp_le_of_moments : (∫ x, Real.exp (f x) ∂μ) ≤ (1 - r)⁻¹ :=
  (integrable_exp_and_integral_le_of_moments hf hf0 hr0 hr hint hm).2

end JabinWang
