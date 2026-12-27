import JabinWang.MarginalError

/-!
# Hellinger affinity and separation of product measures by one bounded test
-/

namespace JabinWang

open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {q r φ : X → ℝ} {m N : ℕ}

private theorem affinity_scalar {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ √q * √r ∧ 2 * (√q * √r) ≤ q + r := by
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_nonneg (√q - √r), sq_sqrt hq, sq_sqrt hr]

private theorem affinity_test {q r z : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hz : |z| ≤ 1) (a : ℝ) :
    4 * a * (q * z - r * z) ≤ a ^ 2 * (q + r) + 8 * ((q + r) - 2 * (√q * √r)) := by
  have hu : a ^ 2 * z ^ 2 * (q + r) ≤ a ^ 2 * (q + r) := by
    have hb := sq_le_sq.mpr (hz.trans (le_abs_self 1))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (by simpa using hb)) (add_nonneg hq hr)
  have h := add_nonneg (sq_nonneg (a * z * √q - 2 * (√q - √r)))
    (sq_nonneg (a * z * √r - 2 * (√q - √r)))
  ring_nf at h
  rw [sq_sqrt hq,sq_sqrt hr] at h
  linarith only [h,hu]

noncomputable def affinity (μ : Measure X) (q r : X → ℝ) := ∫ x, √(q x) * √(r x) ∂μ

private theorem affinity_integrable (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x)
    (iq : Integrable q μ) (ir : Integrable r μ) :
    Integrable (fun x => √(q x) * √(r x)) μ := by
  refine (iq.add ir).mono' (iq.aemeasurable.sqrt.mul ir.aemeasurable.sqrt).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
  have ha := affinity_scalar (hq x) (hr x)
  rw [Real.norm_of_nonneg ha.1, Pi.add_apply]
  linarith [ha.2,ha.1]

theorem affinity_le (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x)
    (hm : ∫ x, q x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    affinity μ q r ≤ 1 - ((∫ x, q x * φ x ∂μ) - ∫ x, r x * φ x ∂μ) ^ 2 / 8 := by
  have iq := integrable_of_integral_eq_one hm
  have ir := integrable_of_integral_eq_one hn
  have ih := affinity_integrable hq hr iq ir
  have ht : BoundedObservable φ := ⟨hφ,1,hb⟩
  have hi := ht.weighted iq
  have hj := ht.weighted ir
  let a := (∫ x, q x * φ x ∂μ) - ∫ x, r x * φ x ∂μ
  have hh := iq.add'' ir
  have hf := hh.sub' (ih.const_mul 2)
  have h := integral_mono ((hi.sub' hj).const_mul (4 * a))
    ((hh.const_mul (a ^ 2)).add'' (hf.const_mul 8)) (fun x => affinity_test (hq x) (hr x) (hb x) a)
  rw [integral_const_mul,integral_sub hi hj,integral_add (hh.const_mul _) (hf.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hh (ih.const_mul 2),integral_const_mul,
    integral_add iq ir,hm,hn] at h
  change 4 * a * a ≤ a ^ 2 * (1 + 1) + 8 * (1 + 1 - 2 * affinity μ q r) at h
  change affinity μ q r ≤ 1 - a ^ 2 / 8
  linarith

private theorem overlap_bound {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (he : a ^ 2 = u * v) : u + v - 2 * a ≤ |u - v| := by
  rcases le_total u v with h|h
  · have hl : u ≤ a := by nlinarith [mul_le_mul_of_nonneg_left h hu]
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  have hl : v ≤ a := by nlinarith [mul_le_mul_of_nonneg_right h hv]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

variable [IsProbabilityMeasure μ]

theorem affinity_power_le_L1 (m : ℕ) (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x)
    (hm : ∫ x, q x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1) :
    ENNReal.ofReal (2 * (1 - affinity μ q r ^ m)) ≤
      eLpNorm (productDensity m q - productDensity m r) 1 (Measure.pi fun _ => μ) := by
  let ν := Measure.pi fun _ : Fin m => μ
  let a (x : X) := √(q x) * √(r x)
  have ha (x) : 0 ≤ a x := (affinity_scalar (hq x) (hr x)).1
  have hi : Integrable a μ :=
    affinity_integrable hq hr (integrable_of_integral_eq_one hm) (integrable_of_integral_eq_one hn)
  have hsq (x) : productDensity m a x ^ 2 = productDensity m q x * productDensity m r x := by
    unfold productDensity
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by simp only [a, mul_pow, sq_sqrt (hq _), sq_sqrt (hr _)])
  have iq := integrable_of_integral_eq_one (integral_productDensity m hm)
  have ir := integrable_of_integral_eq_one (integral_productDensity m hn)
  have ia : Integrable (productDensity m a) ν := by
    exact Integrable.fintype_prod (fun _ => hi)
  have hl := integral_mono ((iq.add'' ir).sub' (ia.const_mul 2))
    (iq.sub ir).norm (fun x => by
      simp only [Pi.sub_apply,Real.norm_eq_abs]
      exact overlap_bound (productDensity_nonneg m hq x) (productDensity_nonneg m hr x)
        (productDensity_nonneg m ha x) (hsq x))
  have he : (∫ x, productDensity m a x ∂ν) = affinity μ q r ^ m := by
    unfold productDensity ν
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
    rfl
  rw [integral_sub (iq.add'' ir) (ia.const_mul 2), integral_const_mul, integral_add iq ir,
    integral_productDensity m hm, integral_productDensity m hn, he] at hl
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (iq.sub ir)]
  exact ENNReal.ofReal_le_ofReal (le_trans (by linarith only) hl)

/-- A bounded observation with different means forces product laws
apart as their order grows. The distance here has maximum two. -/
theorem tensor_separation (m : ℕ) (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x)
    (hm : ∫ x, q x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    let D := (∫ x, q x * φ x ∂μ) - ∫ x, r x * φ x ∂μ
    ENNReal.ofReal (2 * (1 - exp (-(m * D ^ 2 / 8)))) ≤
      eLpNorm (productDensity m q - productDensity m r) 1 (Measure.pi fun _ => μ) := by
  intro D
  have ha : 0 ≤ affinity μ q r :=
    integral_nonneg fun x => (affinity_scalar (hq x) (hr x)).1
  have hx : affinity μ q r ≤ exp (-(D ^ 2 / 8)) := by
    refine (affinity_le hq hr hm hn hφ hb).trans ?_
    convert Real.add_one_le_exp (-(D ^ 2 / 8)) using 1
    change 1 - D ^ 2 / 8 = _
    ring
  have hp := pow_le_pow_left₀ ha hx m
  rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc] at hp
  exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hp 1) (by norm_num))) (affinity_power_le_L1 m hq hr hm hn)

theorem productDistance_le_marginalErrors {p : (Fin N → X) → ℝ} (hle : m ≤ N)
    (hp : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hm : ∫ x, q x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1) :
    eLpNorm (productDensity m q - productDensity m r) 1 (Measure.pi fun _ => μ) ≤
      marginalError μ m p r + marginalError μ m p q := by
  let a := Fin.castLEEmb hle
  have hi := integrable_of_integral_eq_one (marginalDensity_mass a hp)
  have hq := integrable_of_integral_eq_one (integral_productDensity m hm)
  have hr := integrable_of_integral_eq_one (integral_productDensity m hn)
  have h := eLpNorm_sub_le (hi.sub hr).aestronglyMeasurable (hi.sub hq).aestronglyMeasurable
    (le_refl (1 : ℝ≥0∞))
  rw [sub_sub_sub_cancel_left] at h
  exact h.trans (add_le_add (marginal_le_error a) (marginal_le_error a))

theorem marginalError_le_two {p : (Fin N → X) → ℝ} (m : ℕ)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ y, 0 ≤ r y) (hn : ∫ y, r y ∂μ = 1) :
    marginalError μ m p r ≤ 2 := by
  have hu {f : (Fin m → X) → ℝ} (hf : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ f x)
      (hi : (∫ x, f x ∂Measure.pi fun _ => μ) = 1) :
      eLpNorm f 1 (Measure.pi fun _ => μ) = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (integrable_of_integral_eq_one hi),
      integral_congr_ae (hf.mono fun _ hx => Real.norm_of_nonneg hx),hi,ENNReal.ofReal_one]
  refine iSup_le fun a => ?_
  have he := marginalDensity_mass a hm
  have hi := integral_productDensity m hn
  refine (eLpNorm_sub_le (integrable_of_integral_eq_one he).aestronglyMeasurable
    (integrable_of_integral_eq_one hi).aestronglyMeasurable le_rfl).trans ?_
  rw [hu (marginalDensity_nonneg a hp) he,
    hu (ae_of_all _ (productDensity_nonneg m hr)) hi, one_add_one_eq_two]

end JabinWang
