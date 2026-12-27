import Checks.HeatObservation

/-!
# A time window detecting diffusion errors uniformly in both diffusivities
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}

/-- The observation fits into the prescribed interval and precedes
the decay of the faster mode by more than a factor of e. -/
noncomputable def window (σ τ T : ℝ) : ℝ := T / (1 + (2 * π)^2 * max σ τ * T)

noncomputable def scale (σ τ T : ℝ) : ℝ := (2 * π)^2 * window σ τ T * |σ-τ|

theorem window_mem (hT : 0 ≤ T) (hσ : 0 ≤ σ) (_hτ : 0 ≤ τ) :
    window σ τ T ∈ Icc 0 T := by
  unfold window
  exact ⟨by positivity, div_le_self hT (le_add_of_nonneg_right (by positivity))⟩

theorem scale_nonneg (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    0 ≤ scale σ τ T :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (window_mem hT hσ hτ).1) (abs_nonneg _)

theorem window_decay (hT : 0 ≤ T) (hσ : 0 ≤ σ) (_hτ : 0 ≤ τ) :
    exp (-1) / 2 ≤ heatAmplitude (max σ τ) (window σ τ T) := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply exp_le_exp.mpr
  rw [window, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- No positive lower bound on either diffusivity is needed. -/
theorem window_lower (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    exp (-1) / 2 * scale σ τ T ≤
      |heatAmplitude τ (window σ τ T) - heatAmplitude σ (window σ τ T)| := by
  have ht := (window_mem hT hσ hτ).1
  apply le_trans (mul_le_mul_of_nonneg_right (window_decay hT hσ hτ)
    (scale_nonneg hT hσ hτ))
  unfold scale
  rw [← mul_assoc, ← mul_assoc]
  rcases le_total τ σ with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (amplitude_gap ht he (le_max_left _ _)).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he),
      abs_sub_comm (heatAmplitude τ _)]
    exact (amplitude_gap ht he (le_max_right _ _)).trans (le_abs_self _)

theorem amplitude_half (hσ : 0 ≤ σ) (hs : 0 ≤ s) : heatAmplitude σ s ≤ 1/2 := by
  unfold heatAmplitude
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [exp_le_one_iff, neg_mul, neg_mul]
  exact neg_nonpos.mpr (by positivity)

private theorem upper_side (hτ : 0 ≤ τ) (he : τ ≤ σ) (hs : s ∈ Icc 0 T) :
    let D := heatAmplitude τ s - heatAmplitude σ s
    D ≤ 1/2 * (2*π)^2 * T * (σ-τ) ∧ σ * D ≤ σ-τ := by
  intro D
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (-((2 * π)^2 * s * (σ - τ))))
    (heatAmplitude_pos τ s).le
  have he' : heatAmplitude τ s * exp (-((2 * π)^2 * s * (σ - τ))) = heatAmplitude σ s := by
    rw [heatAmplitude, heatAmplitude, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  rw [he'] at hu
  have hh : D ≤ heatAmplitude τ s * ((2 * π)^2 * s) * (σ - τ) := by
    unfold D
    linarith only [hu]
  have ha := amplitude_half hτ hs.1
  have hd := sub_nonneg.mpr he
  constructor
  · rw [mul_assoc (1/2)]
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul ha
      (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hs.1)
      (by norm_num)) hd)
  · have hb : τ * (heatAmplitude τ s * ((2 * π)^2 * s)) ≤ 1/2 := by
      let x := (2 * π)^2 * τ * s
      have hx : x ≤ exp x := by linarith only [add_one_le_exp x]
      have hy := mul_le_mul_of_nonneg_right hx (exp_pos (-x)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at hy
      unfold heatAmplitude
      rw [neg_mul, neg_mul]
      unfold x at hy
      linarith only [hy]
    have ht : D ≤ 1/2 := (sub_le_self _ (heatAmplitude_pos _ _).le).trans ha
    nlinarith only [mul_le_mul_of_nonneg_left hh hτ, mul_le_mul_of_nonneg_right hb hd,
      mul_le_mul_of_nonneg_left ht hd]

private theorem upper_ordered (hτ : 0 ≤ τ) (he : τ ≤ σ) (hs : s ∈ Icc 0 T) :
    |heatAmplitude τ s - heatAmplitude σ s| ≤ 3/2 * scale σ τ T := by
  have hT := hs.1.trans hs.2
  have hσ := hτ.trans he
  have hn := (mul_nonneg
    (mul_nonneg (mul_nonneg (heatAmplitude_pos σ s).le (sq_nonneg (2 * π))) hs.1)
      (sub_nonneg.mpr he)).trans (amplitude_gap hs.1 he le_rfl)
  obtain ⟨ha,hb⟩ := upper_side hτ he hs
  rw [abs_of_nonneg hn, scale, window, max_eq_left he, abs_of_nonneg (sub_nonneg.mpr he),
    ← mul_div_assoc, div_mul_eq_mul_div _ _ (σ - τ), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [ha, mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg (2 * π)) hT)]

/-- The same scale controls the discrepancy throughout the interval,
even when the time horizon or either diffusivity is arbitrarily large. -/
theorem window_upper (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hs : s ∈ Icc 0 T) :
    |heatAmplitude τ s - heatAmplitude σ s| ≤ 3/2 * scale σ τ T := by
  rcases le_total τ σ with he|he
  · exact upper_ordered hτ he hs
  · have h := upper_ordered hσ he hs
    simpa only [scale, window, max_comm τ σ, abs_sub_comm τ σ,
      abs_sub_comm (heatAmplitude σ s)] using h

end Checks.DiffusionGradient

end JabinWang
