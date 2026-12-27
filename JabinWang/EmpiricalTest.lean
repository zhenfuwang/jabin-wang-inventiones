import JabinWang.Proposition3
import JabinWang.TensorMoment
import JabinWang.DensityOverlap

/-!
# An empirical mean square bound by the relative entropy
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
  {φ r : X → ℝ} {p : (Fin N → X) → ℝ}

noncomputable def empiricalGap (ν : Measure X) (φ : X → ℝ) (x : Fin N → X) : ℝ :=
  (∫ y, φ y ∂empiricalLaw x) - ∫ y, φ y ∂ν

theorem BoundedObservable.empirical (h : BoundedObservable φ) (ν : Measure X) :
    BoundedObservable (empiricalGap (N := N) ν φ) := by
  unfold empiricalGap
  simp_rw [integral_empirical _ h.measurable]
  exact (BoundedObservable.sum_div (f := fun i : Fin N => fun x : Fin N → X => φ (x i))
    (fun i => h.comp (measurable_pi_apply i)) N).sub_const _

/-- Average over configurations for a single, deterministic test. -/
noncomputable def empiricalMSE (μ : Measure X) (p : (Fin N → X) → ℝ) (r φ : X → ℝ) : ℝ :=
  ∫ x, p x * empiricalGap (lawOfDensity μ r) φ x ^ 2 ∂Measure.pi fun _ => μ

theorem empiricalMSE_nonneg (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x) :
    0 ≤ empiricalMSE μ p r φ :=
  integral_nonneg_of_ae (hp.mono fun _ h => mul_nonneg h (sq_nonneg _))


theorem BoundedObservable.sampleMean (h : BoundedObservable φ) :
    BoundedObservable (fun x : Fin N → X => ∫ y, φ y ∂empiricalLaw x) := by
  simp_rw [integral_empirical _ h.measurable]
  exact BoundedObservable.sum_div (f := fun i : Fin N => fun x : Fin N → X => φ (x i))
    (fun i => h.comp (measurable_pi_apply i)) N

theorem empiricalMSE_expansion (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hφ : BoundedObservable φ) :
    let f := fun x : Fin N → X => ∫ y, φ y ∂empiricalLaw x
    let a := ∫ y, φ y ∂lawOfDensity μ r
    let m := Measure.pi fun _ : Fin N => μ
    empiricalMSE μ p r φ =
      (∫ x, p x * f x ^ 2 ∂m) - 2 * a * (∫ x, p x * f x ∂m) + a ^ 2 := by
  intro f a m
  have hi := integrable_of_integral_eq_one hm
  have hf : BoundedObservable f := hφ.sampleMean
  have he (x) : p x * empiricalGap (lawOfDensity μ r) φ x ^ 2 =
      p x * f x ^ 2 - 2 * a * (p x * f x) + a ^ 2 * p x := by
    change p x * (f x - a) ^ 2 = _
    ring
  have h₁ := (hf.pow 2).weighted hi
  have h₂ := (hf.weighted hi).const_mul (2 * a)
  unfold empiricalMSE
  simp_rw [he]
  have hd : Integrable (fun x => p x * f x ^ 2 - 2 * a * (p x * f x)) m := h₁.sub h₂
  rw [integral_add hd (hi.const_mul _),integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,hm,mul_one]

theorem empiricalMSE_congr {p' : (Fin N → X) → ℝ} {r' : X → ℝ}
    (hp : p =ᵐ[Measure.pi fun _ => μ] p') (hr : r =ᵐ[μ] r') :
    empiricalMSE μ p r φ = empiricalMSE μ p' r' φ := by
  have hν : lawOfDensity μ r = lawOfDensity μ r' :=
    withDensity_congr_ae (hr.mono fun _ hx => congrArg ENNReal.ofReal hx)
  unfold empiricalMSE
  rw [hν]
  exact integral_congr_ae (hp.mono fun _ hx => congrArg (· * _) hx)

variable [IsProbabilityMeasure μ]

theorem empirical_log_bound (hN : 0 < N) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    logMoment (Measure.pi fun _ : Fin N => μ)
      (fun x => (N / 4 : ℝ) * empiricalGap μ φ x ^ 2) ≤ log √2 := by
  have ht : BoundedObservable φ := ⟨hφ,1,hb⟩
  have hn := ((ht.empirical (N := N) μ).pow 2).const_mul (N / 4)
  rw [← exp_le_exp,hn.exp_logMoment,exp_log (by positivity)]
  simpa only [empiricalGap,div_mul_eq_mul_div] using (proposition3 hN hφ (ae_of_all μ hb)).2

/-- This estimate does not require independence or any permutation
invariance under the interacting law. -/
theorem empiricalMSE_le (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hn : ∫ y, r y ∂μ = 1)
    (hfin : particleKL μ p r ≠ ∞) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    empiricalMSE μ p r φ ≤ 4 * ((particleKL μ p r).toReal + log √2 / N) := by
  let ν := lawOfDensity μ r
  haveI : IsProbabilityMeasure ν := lawOfDensity_probability (ae_of_all _ fun y => (hr y).le) hn
  have ht : BoundedObservable φ := ⟨hφ,1,hb⟩
  have hu := (particleKL_log_test hN hp hm hr hMr hn hfin
    (((ht.empirical (N := N) ν).pow 2).const_mul (N / 4))).trans
      (add_le_add_left (empirical_log_bound (μ := ν) hN hφ hb) _)
  have he (x : Fin N → X) : p x * (N / 4 * empiricalGap ν φ x ^ 2) =
      N / 4 * (p x * empiricalGap ν φ x ^ 2) := by ring
  simp_rw [he] at hu
  rw [integral_const_mul] at hu
  change (N / 4 : ℝ) * empiricalMSE μ p r φ ≤ _ at hu
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply (mul_le_mul_iff_right₀ (show 0 < (N / 4 : ℝ) by positivity)).mp
  refine hu.trans_eq ?_
  field_simp

end JabinWang
