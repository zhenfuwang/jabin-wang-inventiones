import JabinWang.GaussianUpper

/-!
# One fixed summand and independent centered summands
-/

namespace JabinWang
open MeasureTheory Real ProbabilityTheory
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {ψ : X → X → ℝ} {B d : ℝ} {N : ℕ}

theorem centered_mgf_bound (hφ : Measurable φ) (hB : 0 ≤ B) (hb : ∀ x, |φ x| ≤ B)
    (hc : ∫ x, φ x ∂μ = 0) (t : ℝ) :
    (∫ x, exp (t * φ x) ∂μ) ≤ exp (B ^ 2 * t ^ 2 / 2) := by
  have hi : ∀ᵐ x ∂μ, φ x ∈ Set.Icc (-B) B := ae_of_all _ fun x => abs_le.mp (hb x)
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hφ.aemeasurable hi hc
  have hh := h.mgf_le t
  have he : (‖B - -B‖₊ / 2 : ℝ≥0) = B.toNNReal := by
    ext
    simp [Real.toNNReal_of_nonneg hB,
      abs_of_nonneg (show 0 ≤ B + B by positivity)]
  rw [he] at hh
  simpa [mgf,Real.toNNReal_of_nonneg hB] using hh

theorem shifted_mgf (N : ℕ) (hφ : Measurable φ) (hB : 0 ≤ B) (hb : ∀ x, |φ x| ≤ B)
    (hc : ∫ x, φ x ∂μ = 0) (d t : ℝ) :
    (∫ x, exp (t * (d + tensorSum N φ x)) ∂Measure.pi fun _ => μ) ≤
      exp (t * d) * exp (N * (B ^ 2 * t ^ 2 / 2)) := by
  simp only [tensorSum,mul_add,Real.exp_add,Finset.mul_sum,Real.exp_sum]
  rw [integral_const_mul,integral_fintype_prod_eq_pow (fun y => exp (t * φ y)),
    Fintype.card_fin,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le)
    (centered_mgf_bound hφ hB hb hc t) _) (exp_pos _).le

theorem shifted_evenMoment (N : ℕ) (hφ : Measurable φ) (hB : 0 ≤ B) (hb : ∀ x, |φ x| ≤ B)
    (hc : ∫ x, φ x ∂μ = 0) (hd : |d| ≤ B) (t : ℝ) :
    evenMoment (Measure.pi fun _ => μ) (fun x => d + tensorSum N φ x) t ≤
      exp (((N : ℝ) + 1) * B ^ 2 * t ^ 2 / 2) := by
  have hp := shifted_mgf N hφ hB hb hc d t
  have hm := shifted_mgf N hφ hB hb hc d (-t)
  rw [neg_sq,neg_mul] at hm
  have hh : cosh (t * d) ≤ exp (B ^ 2 * t ^ 2 / 2) := by
    refine (cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_pow,mul_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (hd.trans (le_abs_self _))) (sq_nonneg _)) (by norm_num)
  refine (div_le_div_of_nonneg_right (add_le_add hp hm) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← add_mul,← div_mul_eq_mul_div,← Real.cosh_eq]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem shifted_square_bound (N : ℕ) (hφ : Measurable φ) (hB : 0 ≤ B) (hb : ∀ x, |φ x| ≤ B)
    (hc : ∫ x, φ x ∂μ = 0) (hd : |d| ≤ B) (hs : 2 * B ^ 2 < 1) :
    (∫ x, exp ((d + tensorSum N φ x) ^ 2 / (N + 1 : ℝ)) ∂Measure.pi fun _ => μ) ≤
      1 / √(1 - 2 * B ^ 2) := by
  have ho : BoundedObservable φ := ⟨hφ,B,hb⟩
  have hf : BoundedObservable (fun x => d + tensorSum N φ x) := by
    simpa only [sub_neg_eq_add,add_comm] using (ho.tensorSum N).sub_const (-d)
  have he : 2 * (1 / (N + 1 : ℝ)) * ((N + 1 : ℝ) * B ^ 2) = 2 * B ^ 2 := by field_simp
  have hu := exp_square_le_even hf (by positivity : 0 ≤ 1 / (N + 1 : ℝ))
    (he.trans_lt hs) (shifted_evenMoment N hφ hB hb hc hd)
  rw [he] at hu
  simpa only [one_div,inv_mul_eq_div] using hu

end JabinWang
