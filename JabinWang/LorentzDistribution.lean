import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Distribution functions for Proposition 2

A weak Lᵈ bound with scale B controls the integral over a set of mass
s by q B s^(1/q), where q is conjugate to d. Split the layer-cake
integral at B s^(-1/d). The proof applies on any finite measure space.
-/

namespace JabinWang
open MeasureTheory Set Real Filter
open scoped ENNReal

/-- Tail estimate in the normalization of Proposition 2.
The scale is a positive upper bound for the weak Lᵈ quasi-norm. -/
structure LorentzBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : ℕ) (f : X → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  measurable : Measurable f
  tail : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ |f x|} ≤ (B / t) ^ d

namespace LorentzBound
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {d : ℕ} {f : X → ℝ} {B q : ℝ}

omit [IsFiniteMeasure μ] in
theorem abs (h : LorentzBound μ d f B) : LorentzBound μ d (fun x => |f x|) B :=
  ⟨h.pos, (continuous_abs.measurable.comp h.measurable), fun t ht => by simpa only [abs_abs] using h.tail t ht⟩

private theorem tail_integral (h : LorentzBound μ d f B)
    (hd : 1 < (d : ℝ)) {T : ℝ} (hT : 0 < T) (S : Set X) :
    (∫⁻ t in Ioi T, (μ.restrict S) {x | t ≤ |f x|}) ≤
      ENNReal.ofReal ((B / T) ^ d * T / (d - 1 : ℝ)) := by
  have hneg : -(d : ℝ) < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hneg hT).const_mul (B ^ d)
  have hB := h.pos
  have hn : 0 ≤ᵐ[volume.restrict (Ioi T)] (fun t : ℝ => B ^ d * t ^ (-(d : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := hT.trans ht
    change 0 ≤ B ^ d * t ^ (-(d : ℝ))
    positivity
  have he : (∫ t in Ioi T, B ^ d * t ^ (-(d : ℝ))) = (B / T) ^ d * T / (d - 1 : ℝ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hneg hT, Real.rpow_add_one hT.ne',
      Real.rpow_neg hT.le, Real.rpow_natCast, div_pow]
    rw [show -(d : ℝ) + 1 = -((d : ℝ) - 1) by ring, neg_div_neg_eq]
    ring
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := hT.trans ht
  refine le_trans (Measure.restrict_le_self _) ?_
  rw [Real.rpow_neg ht'.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact (ofReal_measureReal (μ := μ) (s := {x | t ≤ |f x|})).symm.le.trans
    (ENNReal.ofReal_le_ofReal (h.tail t ht'))

private theorem split_integral (h : LorentzBound μ d f B)
    (hd : 1 < (d : ℝ)) {T : ℝ} (hT : 0 < T) (S : Set X) :
    (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) ≤
      ENNReal.ofReal (μ.real S * T + (B / T) ^ d * T / (d - 1 : ℝ)) := by
  have hD : Disjoint (Ioc 0 T) (Ioi T) := disjoint_left.mpr fun _ hx hy => hy.not_ge hx.2
  have hB := h.pos
  have hd' : 0 < (d : ℝ) - 1 := sub_pos.mpr hd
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

theorem distribution (h : LorentzBound μ d f B) (hq : Real.HolderConjugate (d : ℝ) q)
    (S : Set X) : (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) ≤
      ENNReal.ofReal (q * B * μ.real S ^ q⁻¹) := by
  by_cases hz : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
    exact zero_le _
  have hs : 0 < μ.real S := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have hd := hq.lt
  have hd₀ : (0 : ℝ) < d := by linarith
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  let T := B / μ.real S ^ (d : ℝ)⁻¹
  have hB := h.pos
  have hT : 0 < T := by unfold T; positivity
  have ht : (B / T) ^ d = μ.real S := by
    rw [show B / T = μ.real S ^ (d : ℝ)⁻¹ by unfold T; field_simp,
      ← Real.rpow_mul_natCast hs.le, inv_mul_cancel₀ hd₀.ne', Real.rpow_one]
  have he : μ.real S * T = B * μ.real S ^ q⁻¹ := by
    rw [show q⁻¹ = 1 - (d : ℝ)⁻¹ by linarith [hq.inv_add_inv_eq_one],
      Real.rpow_sub hs, Real.rpow_one]
    unfold T
    ring
  refine (h.split_integral hd hT S).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [ht, he]
  conv_rhs => lhs; lhs; rw [hq.conjugate_eq]
  field_simp
  ring

theorem integrable (h : LorentzBound μ d f B) (hd : 1 < d) : Integrable f μ := by
  refine ⟨h.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hq := Real.HolderConjugate.conjExponent (show (1 : ℝ) < d by exact_mod_cast hd)
  simpa only [Real.norm_eq_abs, Measure.restrict_univ] using
    (h.distribution hq univ).trans_lt ENNReal.ofReal_lt_top

theorem setIntegral_le (h : LorentzBound μ d f B) (hq : Real.HolderConjugate (d : ℝ) q)
    (S : Set X) : (∫ x in S, |f x| ∂μ) ≤ q * B * μ.real S ^ q⁻¹ := by
  have hq' := hq.symm.pos
  have hB := h.pos
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg (f x))
    (continuous_abs.measurable.comp h.measurable).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (h.distribution hq S)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end LorentzBound
end JabinWang
