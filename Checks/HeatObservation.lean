import Checks.HeatProfile
import JabinWang.TensorObservation

/-!
# A Fourier observation of the heat profile

A quarter-period translation gives the exact second moment of the
cosine mode. Its expectation separates two heat profiles at positive
times and gives a lower bound quadratic in their diffusivity gap.
-/

namespace JabinWang.Checks
open MeasureTheory Real Set
open scoped ENNReal

variable {d N : ℕ} {s σ τ M : ℝ}

private theorem cosine_square (j : Fin d) : PeriodicTest (fun x => cosinePotential j x ^ 2) :=
  ⟨(cosine_pair j).test.1.pow 2, fun b x => congrArg (fun y : ℝ => y ^ 2) ((cosine_pair j).test.2 b x)⟩

theorem cosine_second_moment (j : Fin d) :
    (∫ x, cosinePotential j x ^ 2 ∂torusVolume d) = 1 / 2 := by
  have hs := cosine_square j
  have he (x : Cell d) : cosinePotential j (x + fun _ => 1 / 4) ^ 2 =
      1 - cosinePotential j x ^ 2 := by
    simp only [cosinePotential, Pi.add_apply,
      show (x j + 1 / 4) * (2 * π) = x j * (2 * π) + π / 2 by ring, cos_add_pi_div_two, neg_sq]
    linarith [sin_sq_add_cos_sq (x j * (2 * π))]
  have h := integral_cell_shift hs.2 (fun _ => 1 / 4)
  simp_rw [he] at h
  rw [integral_sub (integrable_const _) hs.integrable, integral_const] at h
  simp at h
  linarith

theorem heat_expectation (σ s : ℝ) :
    (∫ x, heatProfile σ s x * cosinePotential 1 x ∂torusVolume 2) = heatAmplitude σ s / 2 := by
  have hc := (cosine_pair (1 : Fin 2)).test
  have hs := cosine_square (1 : Fin 2)
  have hm : ∫ x, cosinePotential (1 : Fin 2) x ∂torusVolume 2 = 0 := by
    simpa [repulsiveCosine, integral_neg] using repulsive_mean (1 : Fin 2)
  simp only [heatProfile, add_mul, one_mul, mul_assoc, ← sq]
  rw [integral_add hc.integrable (hs.integrable.const_mul _), integral_const_mul,
    hm, cosine_second_moment]
  ring

theorem amplitude_gap (hs : 0 ≤ s) (hτσ : τ ≤ σ) (hσM : σ ≤ M) :
    heatAmplitude M s * (2 * π)^2 * s * (σ - τ) ≤ heatAmplitude τ s - heatAmplitude σ s := by
  have hc : heatAmplitude M s ≤ heatAmplitude σ s := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left hσM (neg_nonpos.mpr (sq_nonneg _))) hs
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((2 * π)^2 * s * (σ - τ)))
    (heatAmplitude_pos σ s).le
  have he' : heatAmplitude σ s * exp ((2 * π)^2 * s * (σ - τ)) = heatAmplitude τ s := by
    rw [heatAmplitude, heatAmplitude, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  rw [he'] at he
  have hj := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (mul_nonneg (sq_nonneg (2 * π)) hs) (sub_nonneg.mpr hτσ))
  linarith

noncomputable def heatLower (M s : ℝ) :=
  (heatAmplitude M s * (2 * π)^2 * s / 2)^2 / 2

theorem heatLower_pos (M : ℝ) (hs : 0 < s) : 0 < heatLower M s := by
  have ha := heatAmplitude_pos M s
  unfold heatLower
  positivity

theorem heat_kl_lower (hN : 0 < N) (hs : 0 ≤ s) (hσ : 0 < σ) (hτ : 0 < τ)
    (hσM : σ ≤ M) (hτM : τ ≤ M) :
    ENNReal.ofReal (heatLower M s * (σ - τ)^2) ≤
      particleKL (torusVolume 2) (productDensity N (heatProfile τ s)) (heatProfile σ s) := by
  have hr := heat_reference hσ s
  have hp := heat_reference hτ s
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h := particleKL_tensor_observation hN
    (ae_of_all _ fun x => hhalf.le.trans (hp.lower s (right_mem_Icc.mpr hs) x))
    (hp.mass s (right_mem_Icc.mpr hs)) (fun x => hhalf.trans_le (hr.lower s (right_mem_Icc.mpr hs) x))
    (hr.slice s).1.continuous.measurable (hr.mass s (right_mem_Icc.mpr hs))
    (cosine_pair (1 : Fin 2)).test.1.continuous.measurable (fun x => abs_cos_le_one _)
  rw [heat_expectation, heat_expectation] at h
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have ha := heatAmplitude_pos M s
  unfold heatLower
  rcases le_total τ σ with hle | hle
  · have hh := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) hs) (sub_nonneg.mpr hle))
      (amplitude_gap hs hle hσM) 2
    linarith
  · have hh := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) hs) (sub_nonneg.mpr hle))
      (amplitude_gap hs hle hτM) 2
    linarith

end JabinWang.Checks
