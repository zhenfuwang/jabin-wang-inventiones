import JabinWang.GaussianTransform

/-!
# Sharp exponential square estimate from the even part of the moment generating function
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {b v : ℝ}

/-- The even part of the moment generating function. A deterministic
shift may keep the full moment generating function from being centered. -/
noncomputable def evenMoment (μ : Measure X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ((∫ x, exp (t * f x) ∂μ) + ∫ x, exp (-t * f x) ∂μ) / 2

theorem gaussian_even_transform (hf : BoundedObservable f) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable (fun t : ℝ => exp (-t ^ 2) * evenMoment μ f t) volume ∧
    (∫ t : ℝ, exp (-t ^ 2) * evenMoment μ f t) =
      √π * (∫ x, exp (f x ^ 2 / 4) ∂μ) := by
  let F (t : ℝ) := exp (-t ^ 2) * ∫ x, exp (t * f x) ∂μ
  obtain ⟨hi,he⟩ := gaussian_transform hf μ
  have hh : Integrable (fun t => F (-t)) volume ∧
      (∫ t : ℝ, F (-t)) = √π * (∫ x, exp (f x ^ 2 / 4) ∂μ) := by
    simpa only [F,neg_sq,one_mul,neg_mul,mul_neg] using
      gaussian_transform (hf.const_mul (-1)) μ
  have hx (t : ℝ) : exp (-t ^ 2) * evenMoment μ f t = (F t + F (-t)) / 2 := by
    simp only [evenMoment,F,neg_sq,← mul_div_assoc,mul_add]
  simp_rw [hx]
  refine ⟨(hi.add hh.1).div_const _,?_⟩
  rw [integral_div,integral_add hi hh.1,he,hh.2]
  ring

/-- The threshold is 2 b v < 1. The extremal constant is attained in
the limit by centered sums of symmetric signs. -/
theorem exp_square_le_even (hf : BoundedObservable f) (hb : 0 ≤ b)
    (hs : 2 * b * v < 1) (hm : ∀ t, evenMoment μ f t ≤ exp (v * t ^ 2 / 2)) :
    (∫ x, exp (b * f x ^ 2) ∂μ) ≤ 1 / √(1 - 2 * b * v) := by
  let c := 2 * √b
  have hc : c ^ 2 = 4 * b := by unfold c; rw [mul_pow,Real.sq_sqrt hb]; ring
  have he (x) : (c * f x) ^ 2 / 4 = b * f x ^ 2 := by rw [mul_pow,hc]; ring
  obtain ⟨hi,heq⟩ := gaussian_even_transform (hf.const_mul c) μ
  simp_rw [he] at heq
  have hd := sub_pos.mpr hs
  have hu (t : ℝ) : exp (-t ^ 2) * evenMoment μ (fun x => c * f x) t ≤
      exp (-(1 - 2 * b * v) * t ^ 2) := by
    have ht : evenMoment μ (fun x => c * f x) t = evenMoment μ f (t * c) := by
      simp only [evenMoment,← mul_assoc,neg_mul]
    rw [ht]
    refine (mul_le_mul_of_nonneg_left (hm _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,mul_pow,hc]
    congr 1
    ring
  have hl := integral_mono hi (integrable_exp_neg_mul_sq hd) hu
  rw [heq,integral_gaussian,Real.sqrt_div pi_pos.le] at hl
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √π)).mp
  rwa [← mul_div_assoc,mul_one]

end JabinWang
