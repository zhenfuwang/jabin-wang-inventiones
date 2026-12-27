import JabinWang.Empirical
import JabinWang.GaussianMoment
import JabinWang.ParticlePinsker

/-!
# Proposition 3 with constants 4 and √2
-/

namespace JabinWang
open MeasureTheory Finset Real ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
  {φ : X → ℝ} {K : X → X → ℝ}

noncomputable def centeredSampleSum (μ : Measure X) (φ : X → ℝ) (x : Fin N → X) : ℝ :=
  ∑ i, (φ (x i) - ∫ y, φ y ∂μ)

omit [IsProbabilityMeasure μ] in
theorem centeredSampleSum_measurable (hφ : Measurable φ) :
    Measurable (centeredSampleSum (N := N) μ φ) := by
  unfold centeredSampleSum
  fun_prop

theorem centeredSampleSum_mgf (N : ℕ) (hφ : Measurable φ) (hb : ∀ᵐ x ∂μ, |φ x| ≤ 1)
    (t : ℝ) :
    Integrable (fun x : Fin N → X => exp (t * centeredSampleSum μ φ x)) (Measure.pi fun _ => μ) ∧
    (∫ x : Fin N → X, exp (t * centeredSampleSum μ φ x) ∂Measure.pi fun _ => μ)
      ≤ exp (N * t ^ 2 / 2) := by
  have hi : ∀ᵐ x ∂μ, φ x ∈ Set.Icc (-1) 1 := hb.mono fun _ h => abs_le.mp h
  have h := hasSubgaussianMGF_of_mem_Icc hφ.aemeasurable hi
  let f (x : X) := exp (t * (φ x - ∫ y, φ y ∂μ))
  have hle : (∫ x, f x ∂μ) ≤ exp (t ^ 2 / 2) := by
    have hh := h.mgf_le t
    norm_num [mgf] at hh
    exact hh
  have hf : Integrable f μ := h.integrable_exp_mul t
  simp only [centeredSampleSum,Finset.mul_sum,Real.exp_sum]
  refine ⟨Integrable.fintype_prod (f := fun _ => f) fun _ => hf,?_⟩
  rw [integral_fintype_prod_eq_pow (f := f),show (N : ℝ) * t ^ 2 / 2 =
    N * (t ^ 2 / 2) by ring,Real.exp_nat_mul,Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hle _

omit [IsProbabilityMeasure μ] in
theorem centeredSampleSum_eq (hN : 0 < N) (x : Fin N → X) (hφ : Measurable φ) :
    centeredSampleSum μ φ x = N * ((∫ y, φ y ∂empiricalLaw x) - ∫ y, φ y ∂μ) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [centeredSampleSum,integral_empirical x hφ,Finset.sum_sub_distrib,Finset.sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub,mul_div_cancel₀ _ hn]

/-- The bound on the representative is required almost everywhere for
the sampling law, which may have atoms. -/
theorem proposition3 (hN : 0 < N) (hφ : Measurable φ) (hb : ∀ᵐ x ∂μ, |φ x| ≤ 1) :
    Integrable (fun x : Fin N → X =>
      exp (N * ((∫ y, φ y ∂empiricalLaw x) - ∫ y, φ y ∂μ) ^ 2 / 4))
        (Measure.pi fun _ => μ) ∧
    (∫ x : Fin N → X, exp (N * ((∫ y, φ y ∂empiricalLaw x) - ∫ y, φ y ∂μ) ^ 2 / 4)
      ∂Measure.pi fun _ => μ) ≤ √2 := by
  have ht := centeredSampleSum_mgf N hφ hb
  have he (x : Fin N → X) : centeredSampleSum μ φ x ^ 2 / (4 * N) =
      N * ((∫ y, φ y ∂empiricalLaw x) - ∫ y, φ y ∂μ) ^ 2 / 4 := by
    rw [centeredSampleSum_eq hN x hφ]
    have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    field_simp
  have h := exp_square_moment (Nat.cast_pos.mpr hN) (centeredSampleSum_measurable hφ)
    (fun t => (ht t).1) (fun t => (ht t).2)
  simp_rw [he] at h
  exact h

end JabinWang
