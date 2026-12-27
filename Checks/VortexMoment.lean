import JabinWang.VortexSmooth
import Checks.HeatProfile

/-!
# The heat mode sees a nonzero velocity

The vertical component cancels on each transverse circle. Evaluating
the horizontal component at a quarter period turns the cosine into a
sine with the same sign as the centered transverse displacement.
-/

namespace JabinWang.Checks.VortexHeat
open MeasureTheory Set Real Vortex
open scoped ENNReal

noncomputable def K := functionKernel (cutoffKernel 1)

noncomputable def point : Cell 2 := fun _ => -(1 / 4)

noncomputable def moment (y : Cell 2) :=
  cutoffKernel 1 0 y * cosinePotential 1 (point - y)

theorem phase (y : Cell 2) :
    cosinePotential 1 (point - y) = -sin (displacement y 1 * (2 * π)) := by
  simp only [cosinePotential, point, Pi.sub_apply, displacement, centered_sub, sub_mul,
    sin_sub_int_mul_two_pi]
  rw [show -(1 / 4 : ℝ) * (2 * π) - y 1 * (2 * π) = -(y 1 * (2 * π) + π / 2) by ring,
    cos_neg, cos_add_pi_div_two]

theorem moment_eq (y : Cell 2) :
    moment y = displacement y 1 * sin (displacement y 1 * (2 * π)) /
      squareRadius (displacement y) * cutoff (squareRadius (displacement y)) := by
  rw [moment, phase, cutoff_eq, velocity, radial, show rotation 0 = -1 from rfl,
    show other 0 = 1 from rfl]
  ring

theorem moment_nonneg : 0 ≤ moment := by
  intro y
  change 0 ≤ moment y
  rw [moment_eq]
  apply mul_nonneg _ cutoff.nonneg
  apply div_nonneg _ (radius_nonneg _)
  obtain ⟨h₁, h₂⟩ := centered_mem (y 1)
  change 0 ≤ centered (y 1) * sin (centered (y 1) * (2 * π))
  rcases le_total 0 (centered (y 1)) with h | h
  · exact mul_nonneg h (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_lt_mul_of_pos_right h₂ pi_pos]))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
      (by nlinarith [mul_le_mul_of_nonneg_right h₁ pi_pos.le]))

private def box := univ.pi fun _ : Fin 2 => Ico (1 / 16 : ℝ) (1 / 8)

private theorem box_pos : 0 < torusVolume 2 box := by
  have hb : box ⊆ univ.pi (fun _ => Ico (0 : ℝ) 1) :=
    fun _ hy i hi => Ico_subset_Ico (by norm_num) (by norm_num) (hy i hi)
  have hm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [torusVolume, Measure.restrict_apply hm,
    inter_eq_self_of_subset_left hb, box, Real.volume_pi_Ico]
  norm_num [Fin.prod_univ_two]
  positivity

private theorem positive_on_box {y : Cell 2} (hy : y ∈ box) : 0 < moment y := by
  have h (i : Fin 2) := hy i (mem_univ _)
  have hy₀ (i : Fin 2) : 0 < y i := lt_of_lt_of_le (by norm_num) (h i).1
  have hy₁ (i : Fin 2) : y i < 1 / 2 := (h i).2.trans (by norm_num)
  have hd := displacement_eq (x := y) fun i => ⟨by linarith [hy₀ i], hy₁ i⟩
  have hr : squareRadius y ≤ 1 / 16 := by
    unfold squareRadius
    have hs (i : Fin 2) : (y i) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (hy₀ i).le (h i).2.le _
    linarith [hs 0, hs 1]
  have h₁ := hy₀ 1
  rw [moment, cutoff_near 1 0 (by rwa [hd]), phase, velocity, radial, hd,
    show rotation 0 = -1 from rfl, show other 0 = 1 from rfl]
  have hs := sin_pos_of_pos_of_lt_pi (x := y 1 * (2 * π)) (by positivity)
    (by nlinarith [mul_lt_mul_of_pos_right (hy₁ 1) pi_pos])
  unfold squareRadius
  simp only [one_mul, neg_one_mul, neg_mul_neg]
  positivity

theorem moment_integrable : Integrable moment (torusVolume 2) :=
  ((cosine_pair (1 : Fin 2)).test.reflect point).integrable_mul_right
    (((cutoff_correction 1).biot_integrable 1).integrable 0)

theorem moment_pos : 0 < ∫ y, moment y ∂torusVolume 2 := by
  rw [integral_pos_iff_support_of_nonneg moment_nonneg moment_integrable]
  exact box_pos.trans_le (measure_mono fun _ hy => (positive_on_box hy).ne')

theorem horizontal {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    0 < kernelConvolution K 0 (heatProfile σ s) point := by
  have hr := (heat_reference hσ s).slice s
  have hk : NegSobolev K := (cutoff_correction 1).biot_mem 1
  rw [hk.convolution_test hr]
  have he : (fun y => cutoffKernel 1 0 y * heatProfile σ s (point - y)) =
      fun y => cutoffKernel 1 0 y + heatAmplitude σ s * moment y := by
    funext y
    unfold moment heatProfile
    ring
  have hi : Integrable (cutoffKernel 1 0) (torusVolume 2) :=
    ((cutoff_correction 1).biot_integrable 1).integrable 0
  have hz : (∫ x, cutoffKernel 1 0 x ∂torusVolume 2) = 0 :=
    (cutoff_correction 1).biot_mean 1 0
  rw [K, functionKernel, he, integral_add hi (moment_integrable.const_mul _),
    integral_const_mul, hz, zero_add]
  exact mul_pos (heatAmplitude_pos _ _) moment_pos

theorem vertical {σ : ℝ} (hσ : 0 < σ) (s : ℝ) (x : Cell 2) :
    K 1 (fun y => heatProfile σ s (x - y)) = 0 := by
  have hi : Integrable (fun y => cutoffKernel 1 1 y * heatProfile σ s (x - y)) (torusVolume 2) :=
    (((heat_reference hσ s).slice s).reflect x).integrable_mul_right
      (((cutoff_correction 1).biot_integrable 1).integrable 1)
  rw [K, functionKernel, cutoff_radial]
  rw [cutoff_radial] at hi
  exact rotatedRadial_cancel _ 1
    (fun a => 1 + heatAmplitude σ s * cos ((x 1 - a) * (2 * π))) hi

end JabinWang.Checks.VortexHeat
