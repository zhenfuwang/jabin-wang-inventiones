import JabinWang.BiotSavart
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Failure of square integrability at the vortex

On the triangle where the longitudinal displacement lies between zero
and the transverse displacement, the square of the velocity has a
nonintegrable transverse marginal. Every bounded correction leaves
this obstruction intact for nonzero circulation.
-/

namespace JabinWang.Vortex
open MeasureTheory Set
open scoped ENNReal

private noncomputable abbrev circle : Measure ℝ := volume.restrict (Ico 0 1)

private theorem triangle_bound {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Ico 0 y) :
    (1 / (2 * y)) ^ 2 ≤ (y / (x ^ 2 + y ^ 2)) ^ 2 := by
  have h := hy.1
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_le_sq' ((neg_nonpos.mpr h.le).trans hx.1) hx.2.le]

private theorem triangle_divergence (g : ℝ × ℝ → ℝ)
    (hpos : ∀ z, 0 ≤ g z)
    (he : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Ico 0 y, g (x,y) = (y / (x ^ 2 + y ^ 2)) ^ 2) :
    ¬ Integrable g (circle.prod circle) := by
  intro h
  have hm := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Ioo (0 : ℝ) (1 / 2) ⊆ Ico 0 1 from
      fun y hy => ⟨hy.1.le, hy.2.trans (by norm_num)⟩)
  have hi : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 (1 / 2)) := by
    apply ((h.integral_prod_right.mono_measure hm).const_mul (4 : ℝ)).mono'
      measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hm h.prod_left_ae] with y hy hi
    have h₀ := hy.1
    have hsub : volume.restrict (Ico 0 y) ≤ circle :=
      Measure.restrict_mono_set _ (Ico_subset_Ico_right (hy.2.trans (by norm_num)).le)
    have hle : (∫ _x : ℝ in Ico 0 y, (1 / (2 * y)) ^ 2) ≤ ∫ x, g (x,y) ∂circle := by
      refine le_trans (integral_mono_ae (integrable_const _) (hi.mono_measure hsub) ?_)
        (integral_mono_measure hsub (ae_of_all _ fun x => hpos (x,y)) hi)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [he y hy x hx]
      exact triangle_bound hy hx
    rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal h₀.le, smul_eq_mul] at hle
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₀)]
    exact le_trans (le_of_eq (show y⁻¹ = 4 * (y * (1 / (2 * y)) ^ 2) by field_simp; ring))
      (mul_le_mul_of_nonneg_left hle (by norm_num))
  have ht := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num :
    (0 : ℝ) ≤ 1 / 2)).mpr hi
  rw [intervalIntegrable_inv_iff, uIcc_of_le (by norm_num)] at ht
  norm_num at ht

theorem velocity_not_memLp_two (i : Fin 2) : ¬ MemLp (velocity i) 2 (torusVolume 2) := by
  intro h
  have ht : torusVolume 2 = Measure.pi (fun _ : Fin 2 => circle) :=
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  have hj : Integrable (fun z => ‖velocity i z‖ ^ 2) (torusVolume 2) :=
    (show MemLp (velocity i) (↑(2 : ℕ)) (torusVolume 2) by simpa using h).integrable_norm_pow
      (by decide)
  rw [ht] at hj
  have hi := ((measurePreserving_finTwoArrow circle).symm
    MeasurableEquiv.finTwoArrow).integrable_comp_of_integrable hj
  fin_cases i
  · refine triangle_divergence _ (fun _ => sq_nonneg _) ?_ hi
    intro y hy x hx
    exact (congrArg (fun a : ℝ => ‖a‖ ^ 2) (velocity_on_square
      (x := MeasurableEquiv.finTwoArrow.symm (x,y)) (by
        intro j; fin_cases j
        · exact ⟨by change -(1 / 2 : ℝ) ≤ x; linarith [hx.1], hx.2.trans hy.2⟩
        · exact ⟨by change -(1 / 2 : ℝ) ≤ y; linarith [hy.1], hy.2⟩)).1).trans
      (show ‖-y / (x ^ 2 + y ^ 2)‖ ^ 2 = _ by rw [neg_div, norm_neg, Real.norm_eq_abs, sq_abs])
  · refine triangle_divergence _ (fun _ => sq_nonneg _) ?_ hi.swap
    intro y hy x hx
    exact (congrArg (fun a : ℝ => ‖a‖ ^ 2) (velocity_on_square
      (x := MeasurableEquiv.finTwoArrow.symm (y,x)) (by
        intro j; fin_cases j
        · exact ⟨by change -(1 / 2 : ℝ) ≤ y; linarith [hy.1], hy.2⟩
        · exact ⟨by change -(1 / 2 : ℝ) ≤ x; linarith [hx.1], hx.2.trans hy.2⟩)).2).trans
      (show ‖y / (y ^ 2 + x ^ 2)‖ ^ 2 = _ by rw [Real.norm_eq_abs, sq_abs, add_comm])

theorem Correction.not_memLp {R : Fin 2 → Cell 2 → ℝ} (h : Correction R)
    {α : ℝ} (hα : α ≠ 0) (i : Fin 2) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ¬ MemLp (biotSavart α R i) p (torusVolume 2) := by
  intro hk
  obtain ⟨B, _, hB⟩ := h.bound
  have hr : MemLp (lift (R i)) 2 (torusVolume 2) :=
    MemLp.of_bound (lift_integrable (h.regular i).continuous).aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB _ _)
  apply velocity_not_memLp_two i
  apply (((hk.mono_exponent hp).sub hr).const_mul α⁻¹).ae_eq
  exact ae_of_all _ fun x => by simp [biotSavart, hα]

end JabinWang.Vortex
