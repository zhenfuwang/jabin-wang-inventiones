import JabinWang.LorentzDistribution
import JabinWang.EnvelopeMoments

/-!
# From weak high moments to strong linear moment growth

An estimate with exponent at least twice the requested moment
places that power of the observable in weak L². The distribution
estimate from Proposition 2 then controls the integral of the power.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {B : ℝ} {m n : ℕ}

theorem LorentzBound.of_power_tail (hf : Measurable f) (hB : 0 < B)
    (hm : 2 ≤ m) (hn : 0 < n)
    (h : ∀ u : ℝ, 0 < u → μ.real {x | u ≤ |f x|} ≤ (B/u) ^ (n*m)) :
    LorentzBound μ 2 (fun x => |f x| ^ n) (B ^ n) := by
  refine ⟨pow_pos hB _, (continuous_abs.measurable.comp hf).pow_const _, fun t ht => ?_⟩
  let u := t ^ ((n : ℝ)⁻¹)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have he : u^n = t := Real.rpow_inv_natCast_pow ht.le hn.ne'
  have hs : {x | t ≤ |(|f x| ^ n)|} ⊆ {x | u ≤ |f x|} := by
    intro x hx
    change t ≤ |(|f x| ^ n)| at hx
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _), ← he] at hx
    exact le_of_pow_le_pow_left₀ hn.ne' (abs_nonneg _) hx
  rcases le_total t (B^n) with hle|hle
  · refine (measureReal_mono (subset_univ _)).trans ?_
    rw [measureReal_univ_eq_one]
    exact one_le_pow₀ ((one_le_div ht).mpr hle)
  refine (measureReal_mono hs).trans ((h u hu).trans ?_)
  rw [pow_mul, div_pow, he]
  exact pow_le_pow_of_le_one (by positivity) ((div_le_one ht).mpr hle) hm

theorem LpGrowth.of_power_tail (hf : Measurable f) (hB : 0 < B) (hm : 2 ≤ m)
    (h : ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u →
      μ.real {x | u ≤ |f x|} ≤ (n * B/u) ^ (n*m)) :
    LpGrowth μ f (2 * B) := by
  intro n hn
  have hn' : 0 < n := hn
  have hl := LorentzBound.of_power_tail hf (show 0 < n * B by positivity) hm hn' (h n hn')
  have hq : Real.HolderConjugate ((2 : ℕ) : ℝ) 2 := by
    norm_num
    exact Real.HolderConjugate.two_two
  have hi := hl.integrable (by decide)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn'.ne'
  have hv : MemLp f n μ := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable hn0 (by simp)).mp
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using hi
  refine ⟨hv, ?_⟩
  have hc := hl.setIntegral_le hq univ
  simp only [Measure.restrict_univ, measureReal_univ_eq_one, Real.one_rpow, mul_one,
    abs_pow, abs_abs] at hc
  have ha : 0 ≤ ∫ x, |f x| ^ n ∂μ := integral_nonneg fun _ => by positivity
  apply le_of_pow_le_pow_left₀ hn'.ne' (by positivity)
  rw [hv.eLpNorm_eq_integral_rpow_norm hn0 (by simp), ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast, Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _), Real.rpow_inv_natCast_pow ha hn'.ne',
    mul_left_comm (n : ℝ), mul_pow]
  exact hc.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn'.ne') (by positivity))

end JabinWang
