import JabinWang.GaussianMoment
import JabinWang.TensorMoment
import JabinWang.ParticlePinsker

/-!
# A Gaussian representation of the exponential of a bounded square
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f : X → ℝ} {b : ℝ}

/-- Linearize the square before taking the expectation. Boundedness
here may depend on the sample size. -/
theorem gaussian_transform (hf : BoundedObservable f) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable (fun t : ℝ => exp (-t ^ 2) * ∫ x, exp (t * f x) ∂μ) volume ∧
    (∫ t : ℝ, exp (-t ^ 2) * ∫ x, exp (t * f x) ∂μ) =
      √π * (∫ x, exp (f x ^ 2 / 4) ∂μ) := by
  let G (z : ℝ × X) := exp (-z.1 ^ 2) * exp (z.1 * f z.2)
  have hg : Measurable G := by have := hf.measurable; unfold G; fun_prop
  have hp (t : ℝ) (x : X) : 0 ≤ G (t,x) := (mul_pos (exp_pos _) (exp_pos _)).le
  have he (x : X) : (∫ t : ℝ, G (t,x)) = √π * exp (f x ^ 2 / 4) := by
    simpa [G] using gaussian_linear zero_lt_one (f x)
  have hb : Integrable (fun x => exp (f x ^ 2 / 4)) μ := by
    simpa only [one_div,inv_mul_eq_div] using
      (((hf.pow 2).const_mul (1 / 4)).exponential.integrable μ)
  have hi : Integrable G (volume.prod μ) := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x =>
      Integrable.of_integral_ne_zero ?_,?_⟩
    · rw [he]
      positivity
    · simp only [Real.norm_eq_abs,abs_of_nonneg (hp _ _),he]
      exact hb.const_mul _
  have hx (t : ℝ) :
      (∫ x, G (t,x) ∂μ) = exp (-t ^ 2) * ∫ x, exp (t * f x) ∂μ := by
    simp only [G,integral_const_mul]
  simp_rw [← hx]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,← integral_const_mul]
  simp_rw [he]

end JabinWang
