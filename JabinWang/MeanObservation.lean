import JabinWang.ParticlePinsker
import JabinWang.TensorMoment
import JabinWang.DensityOverlap

/-!
# One-particle expectations under arbitrary joint laws
-/

namespace JabinWang

open Filter MeasureTheory Real
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {r s φ : X → ℝ} {p : (Fin N → X) → ℝ}

/-- Average of a one-particle observable over all labels, integrated
against the joint density. No symmetry assumption enters this definition. -/
noncomputable def particleMean (μ : Measure X) (p : (Fin N → X) → ℝ) (φ : X → ℝ) :=
  (∫ x, p x * tensorSum N φ x ∂Measure.pi fun _ => μ) / N

theorem particleMean_const_mul (μ : Measure X) (p : (Fin N → X) → ℝ) (φ : X → ℝ) (a : ℝ) :
    particleMean μ p (fun y => a * φ y) = a * particleMean μ p φ := by
  simp only [particleMean,tensorSum,← Finset.mul_sum,mul_left_comm (p _) a,integral_const_mul,
    mul_div_assoc]

omit [IsProbabilityMeasure μ] in
theorem particleMean_sub_const (hN : 0 < N) (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hφ : BoundedObservable φ) (a : ℝ) :
    particleMean μ p (fun x => φ x - a) = particleMean μ p φ - a := by
  have hi := integrable_of_integral_eq_one hm
  simp only [particleMean,tensorSum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_sub]
  have hs := (hφ.tensorSum N).weighted hi
  unfold tensorSum at hs
  rw [integral_sub hs (hi.mul_const _),integral_mul_const,
    hm,one_mul,sub_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

theorem logMoment_tensorSum (μ : Measure X) [SigmaFinite μ] (φ : X → ℝ) (N : ℕ) :
    logMoment (Measure.pi fun _ => μ) (tensorSum N φ) = N * logMoment μ φ := by
  simp only [logMoment,tensorSum, exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x => exp (φ x)), Fintype.card_fin, log_pow]

theorem particleMean_le (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ x, 0 < r x) (hme : Measurable r) (hn : ∫ x, r x ∂μ = 1)
    (hf : particleKL μ p r ≠ ∞) (hφ : BoundedObservable φ) :
    particleMean μ p φ ≤ (particleKL μ p r).toReal + logMoment (lawOfDensity μ r) φ := by
  haveI := lawOfDensity_probability (ae_of_all _ fun x => (hr x).le) hn
  have h := particleKL_log_test hN hp hm hr hme hn hf (hφ.tensorSum N)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mpr
  rw [mul_comm, mul_add, ← logMoment_tensorSum]
  exact h

/-- The squared bias of the mean of a unit observable is bounded by
twice the normalized entropy. This holds without exchangeability. -/
theorem particleMean_gap (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ x, 0 < r x) (hme : Measurable r) (hn : ∫ x, r x ∂μ = 1)
    (hf : particleKL μ p r ≠ ∞) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    (particleMean μ p φ - ∫ x, φ x ∂lawOfDensity μ r) ^ 2 ≤ 2 * (particleKL μ p r).toReal := by
  let ν := lawOfDensity μ r
  haveI : IsProbabilityMeasure ν := lawOfDensity_probability (ae_of_all _ fun x => (hr x).le) hn
  let t := particleMean μ p φ - ∫ x, φ x ∂ν
  have h : BoundedObservable φ := ⟨hφ,1,hb⟩
  have ht := (particleMean_le hN hp hm hr hme hn hf
    ((h.sub_const (∫ x, φ x ∂ν)).const_mul t)).trans
    (add_le_add le_rfl (logMoment_centered ν hφ hb t))
  rw [particleMean_const_mul,particleMean_sub_const hN hm h] at ht
  change t * t ≤ _ + t ^ 2 / 2 at ht
  change t ^ 2 ≤ _
  linarith

theorem particleMean_scaled {B : ℝ} (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ x, 0 < r x) (hme : Measurable r) (hn : ∫ x, r x ∂μ = 1)
    (hf : particleKL μ p r ≠ ∞) (hφ : Measurable φ)
    (hB : 0 < B) (hb : ∀ x, |φ x| ≤ B) :
    (particleMean μ p φ - ∫ x, r x * φ x ∂μ) ^ 2 ≤
      B ^ 2 * (2 * (particleKL μ p r).toReal) := by
  have ht (x) : |B⁻¹ * φ x| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB,mul_one]
    exact hb x
  have hx := particleMean_gap hN hp hm hr hme hn hf (hφ.const_mul _) ht
  rw [particleMean_const_mul,integral_const_mul,← mul_sub,mul_pow,inv_pow,
    inv_mul_le_iff₀ (pow_pos hB 2),lawOfDensity,
    integral_withDensity_eq_integral_toReal_smul hme.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hx
  simpa only [ENNReal.toReal_ofReal (hr _).le,smul_eq_mul] using hx

/-- Entropic convergence implies convergence of every averaged
one-particle expectation, including discontinuous bounded tests. -/
theorem particleMean_tendsto {P : ∀ N : ℕ, (Fin N → X) → ℝ}
    (hp : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ P N x)
    (hm : ∀ N, 0 < N → (∫ x, P N x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ x, 0 < r x) (hme : Measurable r) (hn : ∫ x, r x ∂μ = 1)
    (hl : Tendsto (fun N => particleKL μ (P N) r) atTop (𝓝 0)) (hφ : BoundedObservable φ) :
    Tendsto (fun N => particleMean μ (P N) φ) atTop (𝓝 (∫ x, r x * φ x ∂μ)) := by
  obtain ⟨C,hc⟩ := hφ.bounded
  let B := |C| + 1
  have hB : 0 < B := by unfold B; positivity
  have hb (x) : |φ x| ≤ B := (hc x).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have ht : Tendsto (fun N => (particleKL μ (P N) r).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  have hu := (ht.const_mul 2).const_mul (B ^ 2)
  rw [mul_zero, mul_zero] at hu
  have hs : Tendsto (fun N => (particleMean μ (P N) φ - ∫ x, r x * φ x ∂μ) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
      with n hN hf
    exact particleMean_scaled hN (hp n hN) (hm n hN) hr hme hn hf.ne hφ.measurable hB hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt

end JabinWang
