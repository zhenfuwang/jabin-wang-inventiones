import JabinWang.ParticleDual
import Mathlib.Probability.Moments.SubGaussian

/-!
# The Csiszár–Kullback–Pinsker bound

Use Hoeffding's lemma on a centered test with values originally in
[-1,1]. Testing at the difference of expectations gives the sharp
factor two. The sign of the difference of densities recovers the full
L¹ norm, without the factor one half used in total variation distance.
-/

namespace JabinWang
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

theorem BoundedObservable.const_mul {φ : X → ℝ} (h : BoundedObservable φ) (t : ℝ) :
    BoundedObservable (fun x => t * φ x) := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨h.measurable.const_mul _, |t| * C, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem logMoment_centered (ν : Measure X) [IsProbabilityMeasure ν]
    {φ : X → ℝ} (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) (t : ℝ) :
    logMoment ν (fun x => t * (φ x - ∫ y, φ y ∂ν)) ≤ t ^ 2 / 2 := by
  have hi : ∀ᵐ x ∂ν, φ x ∈ Icc (-1) 1 :=
    ae_of_all _ fun x => abs_le.mp (hb x)
  have h := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hi
  have hφ : BoundedObservable φ := ⟨hm, 1, hb⟩
  rw [← exp_le_exp, ((hφ.sub_const _).const_mul t).exp_logMoment ν]
  have hmom := h.mgf_le t
  norm_num [mgf] at hmom
  exact hmom

theorem test_gap_sq_le [IsProbabilityMeasure ν] {p φ : X → ℝ} {B : ℝ}
    (hm : ∫ x, p x ∂μ = 1) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1)
    (ht : ∀ ψ, BoundedObservable ψ → (∫ x, p x * ψ x ∂μ) ≤ B + logMoment ν ψ) :
    ((∫ x, p x * φ x ∂μ) - ∫ x, φ x ∂ν) ^ 2 ≤ 2 * B := by
  let b := ∫ x, φ x ∂ν
  let t := (∫ x, p x * φ x ∂μ) - b
  have hi := integrable_of_integral_eq_one hm
  have hf : BoundedObservable φ := ⟨hφ, 1, hb⟩
  have hu := (ht _ ((hf.sub_const b).const_mul t)).trans
    (add_le_add le_rfl (logMoment_centered ν hφ hb t))
  have he : (∫ x, p x * (t * (φ x - b)) ∂μ) = t ^ 2 := by
    simp_rw [mul_left_comm (p _) t, mul_sub (p _)]
    rw [integral_const_mul, integral_sub (hf.weighted hi) (hi.mul_const b),
      integral_mul_const, hm, one_mul, sq]
  rw [he] at hu
  change t ^ 2 ≤ _
  linarith only [hu]

theorem l1_sign_test {p q : X → ℝ}
    (hMp : Measurable p) (hMq : Measurable q)
    (hp : Integrable p μ) (hq : Integrable q μ) :
    ∃ φ, Measurable φ ∧ (∀ x, |φ x| ≤ 1) ∧
      (∫ x, ‖(p - q) x‖ ∂μ) = (∫ x, p x * φ x ∂μ) - ∫ x, q x * φ x ∂μ := by
  let φ := fun x => if q x ≤ p x then (1 : ℝ) else -1
  have hm : Measurable φ :=
    Measurable.ite (measurableSet_le hMq hMp) measurable_const measurable_const
  have hb (x) : |φ x| ≤ 1 := by unfold φ; split <;> simp
  have hf : BoundedObservable φ := ⟨hm, 1, hb⟩
  refine ⟨φ, hm, hb, ?_⟩
  rw [← integral_sub (hf.weighted hp) (hf.weighted hq)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.sub_apply, φ]
  split
  · rename_i h
    simp [abs_of_nonneg (sub_nonneg.mpr h)]
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    ring

/-- Pinsker's inequality in the normalization of (11). -/
theorem particleKL_pinsker [IsProbabilityMeasure μ] {N : ℕ} {p : (Fin N → X) → ℝ}
    {r : X → ℝ} (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hn : ∫ y, r y ∂μ = 1) :
    eLpNorm (p - productDensity N r) 1 (Measure.pi fun _ => μ) ^ 2 ≤
      2 * N * particleKL μ p r := by
  by_cases hfin : particleKL μ p r = ∞
  · rw [hfin, ENNReal.mul_top (by positivity)]
    exact le_top
  let ν := Measure.pi fun _ : Fin N => μ.withDensity (fun x => ENNReal.ofReal (r x))
  have hr0 (y) := (hr y).le
  haveI := isProbabilityMeasure_withDensity_of_mass hr0 hn
  have hpi := integrable_of_integral_eq_one hm
  have hri := integrable_of_integral_eq_one (integral_productDensity N hn)
  obtain ⟨φ, hφ, hb, he⟩ := l1_sign_test hMp (measurable_productDensity N hMr) hpi hri
  have hh := test_gap_sq_le (ν := ν) hm hφ hb (fun _ =>
    particleKL_log_test hN hp hm hr hMr hn hfin)
  dsimp only [ν] at hh
  rw [integral_product_test hr0 hMr hn, ← he, ← mul_assoc] at hh
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hpi.sub hri),
    ← ENNReal.ofReal_pow (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal hfin]
  simp

end JabinWang
