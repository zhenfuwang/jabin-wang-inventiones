import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An exponential square moment from subgaussian linear moments
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {b : ℝ}

theorem gaussian_linear (hb : 0 < b) (x : ℝ) :
    (∫ t : ℝ, exp (-b * t ^ 2) * exp (t * x)) =
      √(π / b) * exp (x ^ 2 / (4 * b)) := by
  have h (t : ℝ) : exp (-b * t ^ 2) * exp (t * x) =
      exp (-b * (t - x / (2 * b)) ^ 2) * exp (x ^ 2 / (4 * b)) := by
    rw [← exp_add,← exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [integral_mul_const,integral_sub_right_eq_self (fun u : ℝ => exp (-b * u ^ 2)),
    integral_gaussian]

/-- Integrating the linear moment bound against a Gaussian gives
a dimension-free constant for the exponential of a square. -/
theorem exp_square_moment (hb : 0 < b) (hf : Measurable f)
    (hi : ∀ t : ℝ, Integrable (fun x => exp (t * f x)) μ)
    (hm : ∀ t : ℝ, (∫ x, exp (t * f x) ∂μ) ≤ exp (b * t ^ 2 / 2)) :
    Integrable (fun x => exp (f x ^ 2 / (4 * b))) μ ∧
      (∫ x, exp (f x ^ 2 / (4 * b)) ∂μ) ≤ √2 := by
  let G (z : ℝ × X) := exp (-b * z.1 ^ 2) * exp (z.1 * f z.2)
  have hg : Measurable G := by unfold G; fun_prop
  have hp (t : ℝ) (x : X) : 0 ≤ G (t,x) := (mul_pos (exp_pos _) (exp_pos _)).le
  have hu (t : ℝ) : (∫ x, G (t,x) ∂μ) ≤ exp (-(b / 2) * t ^ 2) := by
    simp only [G]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hm t) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have hgauss := integrable_exp_neg_mul_sq (half_pos hb)
  have hGI : Integrable G (volume.prod μ) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t =>
      (hi t).const_mul (exp (-b * t ^ 2)),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (hp _ _)]
    refine Integrable.mono' hgauss hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (hp t))]
    exact hu t
  have he (x : X) : (∫ t : ℝ, G (t,x)) = √(π / b) * exp (f x ^ 2 / (4 * b)) :=
    gaussian_linear hb (f x)
  have hpos : 0 < √(π / b) := by positivity
  have hi' := hGI.integral_prod_right
  simp_rw [he] at hi'
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') _).mp hi',?_⟩
  have hle := integral_mono hGI.integral_prod_left hgauss hu
  rw [integral_integral_swap hGI,integral_gaussian] at hle
  simp_rw [he] at hle
  rw [integral_const_mul] at hle
  apply (mul_le_mul_iff_right₀ hpos).mp
  refine hle.trans_eq ?_
  rw [← Real.sqrt_mul (by positivity : 0 ≤ π / b)]
  congr 1
  ring

end JabinWang
