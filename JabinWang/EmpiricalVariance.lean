import JabinWang.EmpiricalTest
import JabinWang.ParticleDual

/-!
# Exact empirical risk at a product law
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {r φ : X → ℝ} {p : (Fin N → X) → ℝ}

theorem tensor_second_moment_zero_mean (N : ℕ) (hφ : BoundedObservable φ)
    (h0 : ∫ x, φ x ∂μ = 0) :
    tensorMoment μ φ N 2 = N * ∫ x, φ x ^ 2 ∂μ := by
  have hzero (m : ℕ) : tensorMoment μ φ m 0 = 1 := by simp [tensorMoment]
  induction N with
  | zero => simp [tensorMoment,tensorSum]
  | succ n ih =>
    rw [tensorMoment_succ μ hφ]
    norm_num [Finset.sum_range_succ, Nat.choose, h0, ih, hzero]
    ring

theorem empirical_gap_variance (hN : 0 < N) (hφ : BoundedObservable φ) :
    (∫ X : Fin N → X, empiricalGap μ φ X ^ 2 ∂Measure.pi fun _ => μ) =
      ((∫ x, φ x ^ 2 ∂μ) - (∫ x, φ x ∂μ) ^ 2) / N := by
  let b := ∫ x, φ x ∂μ
  let g := fun x => φ x - b
  have h0 : ∫ x, g x ∂μ = 0 := by
    unfold g
    rw [integral_sub (hφ.integrable μ)
      (integrable_const b)]
    simp [b]
  have hv : (∫ x, g x ^ 2 ∂μ) = (∫ x, φ x ^ 2 ∂μ) - b ^ 2 := by
    have h := (hφ.integrable μ).const_mul (2 * b)
    have he (x) : g x ^ 2 = φ x ^ 2 - 2 * b * φ x + b ^ 2 := by unfold g; ring
    simp_rw [he]
    rw [integral_add (((hφ.pow 2).integrable μ).sub' h) (integrable_const _),
      integral_sub ((hφ.pow 2).integrable _) h, integral_const_mul]
    simp [b]
    ring
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he (x : Fin N → X) : empiricalGap μ φ x = tensorSum N g x / N := by
    rw [empiricalGap,integral_empirical _ hφ.measurable]
    simp only [tensorSum,g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ b hn,b]
  simp_rw [he,div_pow]
  rw [integral_div]
  change tensorMoment μ g N 2 / (N : ℝ) ^ 2 = _
  rw [tensor_second_moment_zero_mean N (hφ.sub_const b) h0,hv]
  unfold b
  field_simp

/-- The exact inverse-particle error holds for every bounded observable.
The product initial condition is only required up to null sets. -/
theorem empiricalMSE_product (hN : 0 < N)
    (hp : p =ᵐ[Measure.pi (fun _ => μ)] productDensity N r)
    (hr : ∀ x, 0 ≤ r x) (hm : Measurable r) (hn : ∫ x, r x ∂μ = 1)
    (hφ : BoundedObservable φ) : empiricalMSE μ p r φ =
      ((∫ x, r x * φ x ^ 2 ∂μ) - (∫ x, r x * φ x ∂μ) ^ 2) / N := by
  haveI := lawOfDensity_probability (ae_of_all _ hr) hn
  have he (f : X → ℝ) : (∫ x, f x ∂lawOfDensity μ r) = ∫ x, r x * f x ∂μ := by
    rw [lawOfDensity,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hr _),smul_eq_mul]
  rw [empiricalMSE_congr hp (ae_eq_refl _), empiricalMSE, ← integral_product_test hr hm hn]
  change (∫ x : Fin N → X, empiricalGap (lawOfDensity μ r) φ x ^ 2
    ∂Measure.pi fun _ => lawOfDensity μ r) = _
  rw [empirical_gap_variance hN hφ, he, he]

end JabinWang
