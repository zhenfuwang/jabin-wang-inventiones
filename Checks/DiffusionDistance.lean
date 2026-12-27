import Checks.DiffusionTest
import Checks.SharpProfile
import JabinWang.WeightedDistance

/-!
# Detecting the diffusion mismatch with many labels
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}


/-- Testing the cosine mode gives a lower bound on the distance
between temperature profiles of distinct diffusivities. -/
theorem tensor_distance (hσ : 0 < σ) (hτ : 0 < τ) (hs : 0 ≤ s) (hk : 0 < k) :
    min (√k * (|heatAmplitude τ s - heatAmplitude σ s| / 4)) 1 / 4 ≤
      ∫ x, |productDensity k (heatProfile τ s) x - productDensity k (heatProfile σ s) x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have h := SharpHeat.cosine_mode
  have he := h.tensor_observation hk (mass hτ hs) (mass hσ hs)
    (ae_of_all _ fun x => (positive hσ hs x).le) h.measurable h.bound
    (heat_expectation τ s) (heat_expectation σ s)
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_div] at he
  simpa only [show (2:ℝ) * 2 = 4 by norm_num] using he

theorem distance_scale (hT : 0 < T) (hM : 0 < M) (hσ : σ ≤ M) (hτ : τ ≤ M)
    (hs : s ∈ Icc (T/2) T) (hk : 0 < k) :
    gap M T * min (√(↑(k+1):ℝ) * |σ-τ|) 1 / 8 ≤
      min (√k * (|heatAmplitude τ s - heatAmplitude σ s| / 4)) 1 := by
  have hr : √(↑(k+1):ℝ) ≤ 2 * √k := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
  apply le_min
  · calc
      _ ≤ gap M T * (2 * √k * |σ-τ|) / 8 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _)))
          (gap_pos M hT).le
      _ = √k * (gap M T * |σ-τ| / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (gap_le hT hM hσ hτ hs) (by norm_num)) (sqrt_nonneg _)
  · have h := mul_le_of_le_one_right (gap_pos M hT).le
      (min_le_right (√(↑(k+1):ℝ) * |σ-τ|) 1)
    linarith only [h, show gap M T ≤ 1 from min_le_right _ _]

theorem many (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ ≤ M) (hτM : τ ≤ M)
    (hs : s ∈ Icc (T/2) T) (hk : 0 < k) (i : Fin (k+1)) :
    slope M T * min (√(↑(k+1):ℝ) * |σ-τ|) 1 ≤
      ∫ x, |tensorPartial (heatProfile τ s) (cellPartial 1 (heatProfile τ s)) i x -
        tensorPartial (heatProfile σ s) (cellPartial 1 (heatProfile σ s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have hs' : s ∈ Icc 0 T := ⟨(half_pos hT).le.trans hs.1, hs.2⟩
  have hM := hσ.trans_le hσM
  have hm := weighted_l1_lower (integral_productDensity k (mass hτ hs'.1))
    (integral_productDensity k (mass hσ hs'.1))
    (ae_of_all _ fun x => Finset.prod_nonneg fun j _ => (positive hσ hs'.1 (x j)).le)
    (heatAmplitude_pos τ s).le (heatAmplitude σ s)
  have hd := (div_le_div_of_nonneg_right (distance_scale hT hM hσM hτM hs hk)
    (by norm_num : (0:ℝ) ≤ 4)).trans (tensor_distance hσ hτ hs'.1 hk)
  have hg := gap_pos M hT
  refine le_trans ?_ (tensor_test hσ hτ hs'.1 i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm.2 pi_pos.le)
  unfold slope
  calc
    _ = π * (heatAmplitude M T / 2 * (gap M T * min (√(↑(k+1):ℝ) * |σ-τ|) 1 / 8 / 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
      (div_le_div_of_nonneg_right (amplitude_mono hM hτM hs') (by norm_num)) hd
      (by positivity) (half_pos (heatAmplitude_pos τ s)).le) pi_pos.le

end Checks.DiffusionGradient

end JabinWang
