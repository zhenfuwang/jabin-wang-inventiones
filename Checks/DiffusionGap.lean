import Checks.HeatObservation

/-!
# A uniform lower bound on the heat amplitude gap
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}


noncomputable def gap (M T : ℝ) :=
  min (heatAmplitude M T * (2 * π)^2 * (T/2)) 1

noncomputable def slope (M T : ℝ) := π * heatAmplitude M T * gap M T / 64

theorem gap_pos (M : ℝ) (hT : 0 < T) : 0 < gap M T := by
  have hp := heatAmplitude_pos M T
  unfold gap
  positivity

theorem slope_pos (M : ℝ) (hT : 0 < T) : 0 < slope M T := by
  have hp := heatAmplitude_pos M T
  have hg := gap_pos M hT
  unfold slope
  positivity

theorem amplitude_le (hσ : 0 < σ) (hs : 0 ≤ s) : heatAmplitude σ s ≤ 1 := by
  have h := (heat_bounds hσ hs 0).2
  simp only [heatProfile, cosinePotential, Pi.zero_apply, zero_mul, cos_zero, mul_one] at h
  linarith

theorem amplitude_mono (hM : 0 < M) (hσ : σ ≤ M) (hs : s ∈ Icc 0 T) :
    heatAmplitude M T ≤ heatAmplitude σ s := by
  unfold heatAmplitude
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply exp_le_exp.mpr
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonpos_left (mul_le_mul hσ hs.2 hs.1 hM.le)
    (neg_nonpos.mpr (sq_nonneg _))

/-- On the second half of the time interval the two amplitudes are
separated by a fixed multiple of the diffusivity mismatch. -/
theorem gap_le (hT : 0 < T) (hM : 0 < M) (hσ : σ ≤ M) (hτ : τ ≤ M)
    (hs : s ∈ Icc (T/2) T) :
    gap M T * |σ-τ| ≤ |heatAmplitude τ s - heatAmplitude σ s| := by
  have hs' : s ∈ Icc 0 T := ⟨(half_pos hT).le.trans hs.1, hs.2⟩
  have ha : gap M T ≤ heatAmplitude M s * (2 * π)^2 * s :=
    (min_le_left _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (amplitude_mono hM le_rfl hs') (sq_nonneg _)) hs.1
      (half_pos hT).le (mul_nonneg (heatAmplitude_pos _ _).le (sq_nonneg _)))
  rcases le_total τ σ with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr he)).trans
      ((amplitude_gap hs'.1 he hσ).trans (le_abs_self _))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he), abs_sub_comm (heatAmplitude τ s)]
    exact (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr he)).trans
      ((amplitude_gap hs'.1 he hτ).trans (le_abs_self _))

end Checks.DiffusionGradient

end JabinWang
