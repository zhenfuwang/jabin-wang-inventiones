import JabinWang.TensorIntegral
import JabinWang.LogProduct

/-!
# Exact normalization of (11) for independent particles

The per-particle relative entropy of two tensor powers is the one-site
relative entropy. The conclusion includes infinite relative entropy
and allows the first density to vanish.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {p r : X → ℝ}

private theorem densityKL_weighted (hp : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hm : ∫ x, p x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (p x))
    (densityKL μ p r ≠ ∞ ↔ Integrable (fun x => Real.log (p x / r x)) ν) ∧
      (densityKL μ p r).toReal = ∫ x, Real.log (p x / r x) ∂ν := by
  intro ν
  have hf : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold ν
  rw [integrable_withDensity_iff_integrable_smul' hpm.ennreal_ofReal hf,
    integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal hf]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  exact densityKL_formula (ae_of_all _ hp) hr hm hn

theorem particleKL_tensor_of_measurable (hN : 0 < N) (hp : ∀ x, 0 ≤ p x)
    (hpm : Measurable p) (hr : ∀ᵐ x ∂μ, 0 < r x)
    (hm : ∫ x, p x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1) :
    particleKL μ (productDensity N p) r = densityKL μ p r := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (p x))
  let m := Measure.pi (fun _ : Fin N => μ)
  let n := Measure.pi (fun _ : Fin N => ν)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_mass hp hm
  have ht : ∀ᵐ x ∂m, 0 < productDensity N r x := by
    have hall := ae_all_iff.mpr fun i : Fin N =>
      (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hr
    exact hall.mono fun x hx => prod_pos fun i _ => hx i
  have ha : ∀ᵐ x ∂ν, 0 < p x ∧ 0 < r x := by
    apply (ae_withDensity_iff hpm.ennreal_ofReal).mpr
    filter_upwards [hr] with x hx hh
    exact ⟨ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hh), hx⟩
  have he : (fun x => Real.log (productDensity N p x / productDensity N r x)) =ᵐ[n]
      (fun x => ∑ i, Real.log (p (x i) / r (x i))) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin N =>
      (measurePreserving_eval (fun _ : Fin N => ν) i).quasiMeasurePreserving.ae ha] with x hx
    have hp' (i) : 0 < p (x i) := (hx i).1
    have hr' (i) : 0 < r (x i) := (hx i).2
    have hp₀ : 0 < productDensity N p x := prod_pos fun i _ => hp' i
    have hr₀ : 0 < productDensity N r x := prod_pos fun i _ => hr' i
    simp only [Real.log_div hp₀.ne' hr₀.ne', log_productDensity hp', log_productDensity hr',
      fun i => Real.log_div (hp' i).ne' (hr' i).ne', sum_sub_distrib]
  obtain ⟨hi, hi'⟩ := densityKL_weighted hp hpm hr hm hn
  obtain ⟨hj, hj'⟩ := densityKL_weighted (productDensity_nonneg N hp)
    (measurable_productDensity N hpm) ht (integral_productDensity N hm) (integral_productDensity N hn)
  rw [withDensity_productDensity N hp hpm hm] at hj hj'
  unfold n ν at he
  unfold m at hj hj'
  rw [integrable_congr he, integrable_tensor_sum_iff (g := fun x => Real.log (p x / r x)) hN,
    ← hi] at hj
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn0' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  unfold particleKL
  by_cases h : densityKL μ p r = ∞
  · have h' : densityKL (Measure.pi fun _ => μ) (productDensity N p) (productDensity N r) = ∞ :=
      not_ne_iff.mp fun h' => hj.mp h' h
    rw [h', h, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top N)]
  have hf : densityKL m (productDensity N p) (productDensity N r) / N ≠ ∞ :=
    (ENNReal.div_lt_top (hj.mpr h) hn0').ne
  rw [integral_congr_ae he, integral_tensor_sum (hi.mp h)] at hj'
  apply (ENNReal.toReal_eq_toReal_iff' hf h).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, hj', hi', mul_div_cancel_left₀ _ hn0]

/-- Formula (11) for an independent law, without a finiteness hypothesis. -/
theorem particleKL_tensor (hN : 0 < N) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hm : ∫ x, p x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1) :
    particleKL μ (productDensity N p) r = densityKL μ p r := by
  have hi := (integrable_of_integral_eq_one hm).aemeasurable
  let q x := max 0 (hi.mk p x)
  have hq : Measurable q := measurable_const.max hi.measurable_mk
  have hpeq : p =ᵐ[μ] q := by
    filter_upwards [hi.ae_eq_mk, hp] with x he hx
    exact (max_eq_right hx).symm.trans (congrArg (max 0) he)
  have hnq : productDensity N p =ᵐ[Measure.pi fun _ => μ] productDensity N q := by
    filter_upwards [ae_all_iff.mpr fun i : Fin N =>
      (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hpeq] with x hx
    exact prod_congr rfl fun i _ => hx i
  rw [particleKL_congr hnq (ae_eq_refl r), densityKL_congr hpeq (ae_eq_refl r)]
  exact particleKL_tensor_of_measurable hN (fun _ => le_max_left _ _) hq hr
    ((integral_congr_ae hpeq.symm).trans hm) hn

end JabinWang
