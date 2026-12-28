import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Set integral bounds from real-exponent weak tails
-/

namespace JabinWang

open MeasureTheory Set Real Filter
open scoped ENNReal

/-- A distribution bound with real exponent. The scale is a positive
upper bound for the weak Lᵖ quasi-norm. -/
structure WeakTail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : ℝ) (f : X → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  measurable : Measurable f
  tail : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ |f x|} ≤ (B / t) ^ d

namespace WeakTail
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {d : ℝ} {f : X → ℝ} {B q : ℝ}

omit [IsFiniteMeasure μ] in
theorem abs (h : WeakTail μ d f B) : WeakTail μ d (fun x => |f x|) B :=
  ⟨h.pos, (continuous_abs.measurable.comp h.measurable), fun t ht => by simpa only [abs_abs] using h.tail t ht⟩

private theorem tail_integral (h : WeakTail μ d f B)
    (hd : 1 < d) {T : ℝ} (hT : 0 < T) (S : Set X) :
    (∫⁻ t in Ioi T, (μ.restrict S) {x | t ≤ |f x|}) ≤
      ENNReal.ofReal ((B / T) ^ d * T / (d - 1)) := by
  have hneg : -d < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hneg hT).const_mul (B ^ d)
  have hB := h.pos
  have hn : 0 ≤ᵐ[volume.restrict (Ioi T)] (fun t : ℝ => B ^ d * t ^ (-d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := hT.trans ht
    change 0 ≤ B ^ d * t ^ (-d)
    positivity
  have he : (∫ t in Ioi T, B ^ d * t ^ (-d)) = (B / T) ^ d * T / (d - 1) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hneg hT, Real.rpow_add_one hT.ne',
      Real.rpow_neg hT.le, Real.div_rpow hB.le hT.le]
    rw [show -d + 1 = -(d - 1) by ring, neg_div_neg_eq]
    ring
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := hT.trans ht
  refine le_trans (Measure.restrict_le_self _) ?_
  rw [Real.rpow_neg ht'.le, ← div_eq_mul_inv, ← Real.div_rpow hB.le ht'.le]
  exact (ofReal_measureReal (μ := μ) (s := {x | t ≤ |f x|})).symm.le.trans
    (ENNReal.ofReal_le_ofReal (h.tail t ht'))

private theorem split_integral (h : WeakTail μ d f B)
    (hd : 1 < d) {T : ℝ} (hT : 0 < T) (S : Set X) :
    (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) ≤
      ENNReal.ofReal (μ.real S * T + (B / T) ^ d * T / (d - 1)) := by
  have hD : Disjoint (Ioc 0 T) (Ioi T) := disjoint_left.mpr fun _ hx hy => hy.not_ge hx.2
  have hB := h.pos
  have hd' : 0 < d - 1 := sub_pos.mpr hd
  rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun x => abs_nonneg (f x))
    (continuous_abs.measurable.comp h.measurable).aemeasurable, ← Ioc_union_Ioi_eq_Ioi hT.le,
    lintegral_union measurableSet_Ioi hD, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (h.tail_integral hd hT S)
  have hm (t : ℝ) : μ.restrict S {x | t ≤ |f x|} ≤ μ S :=
    (measure_mono (subset_univ _) : μ.restrict S _ ≤ μ.restrict S univ).trans_eq
      (Measure.restrict_apply_univ _)
  refine le_trans (lintegral_mono hm) ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

theorem distribution (h : WeakTail μ d f B) (hq : Real.HolderConjugate d q)
    (S : Set X) : (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) ≤
      ENNReal.ofReal (q * B * μ.real S ^ q⁻¹) := by
  by_cases hz : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
    exact zero_le _
  have hs : 0 < μ.real S := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have hd := hq.lt
  have hd₀ : (0 : ℝ) < d := by linarith
  have hd₁ : d - 1 ≠ 0 := by linarith
  let T := B / μ.real S ^ d⁻¹
  have hB := h.pos
  have hT : 0 < T := by unfold T; positivity
  have ht : (B / T) ^ d = μ.real S := by
    rw [show B / T = μ.real S ^ d⁻¹ by unfold T; field_simp,
      ← Real.rpow_mul hs.le, inv_mul_cancel₀ hd₀.ne', Real.rpow_one]
  have he : μ.real S * T = B * μ.real S ^ q⁻¹ := by
    rw [show q⁻¹ = 1 - d⁻¹ by linarith [hq.inv_add_inv_eq_one],
      Real.rpow_sub hs, Real.rpow_one]
    unfold T
    ring
  refine (h.split_integral hd hT S).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [ht, he]
  conv_rhs => lhs; lhs; rw [hq.conjugate_eq]
  field_simp
  ring

theorem integrable (h : WeakTail μ d f B) (hd : 1 < d) : Integrable f μ := by
  refine ⟨h.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hq := Real.HolderConjugate.conjExponent hd
  simpa only [Real.norm_eq_abs, Measure.restrict_univ] using
    (h.distribution hq univ).trans_lt ENNReal.ofReal_lt_top

theorem setIntegral_le (h : WeakTail μ d f B) (hq : Real.HolderConjugate d q)
    (S : Set X) : (∫ x in S, |f x| ∂μ) ≤ q * B * μ.real S ^ q⁻¹ := by
  have hq' := hq.symm.pos
  have hB := h.pos
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg (f x))
    (continuous_abs.measurable.comp h.measurable).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (h.distribution hq S)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end WeakTail

end JabinWang
