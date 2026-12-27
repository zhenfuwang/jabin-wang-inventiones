import Checks.TwoModesProjection
import Checks.TwoModesMoments
import Checks.TwoModesEntropy
import JabinWang.TensorDerivativeLower

/-!
# Testing one derivative against each of the two harmonics
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem harmonic_lower (hn : n ∈ Finset.range 2) (ha : 0 < a) (hb : a ≤ 1) (hs : 0 ≤ s)
    (i : Fin (k+1)) :
    frequency n / 2 * (∫ y,
      |productDensity k (profile a s) y * coeff a s n -
        productDensity k (reference s) y * coeff 0 s n| ∂Measure.pi fun _ => torusVolume 2) ≤
      ∫ x, |tensorPartial (profile a s) (cellPartial 1 (profile a s)) i x -
        tensorPartial (reference s) (cellPartial 1 (reference s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have hp := profile_test ha.le hb s
  have hq := profile_test le_rfl zero_le_one s
  exact tensorPartial_lower hp.integrable (positive ha.le hb hs) hq.integrable
    (positive le_rfl zero_le_one hs) (hp.partial 1).integrable (hq.partial 1).integrable
    (derivative_test hn ha.le hb s) i

theorem many_lower (hk : 0 < k) (ha : 0 < a) (hb : a ≤ 1) (hs : 0 ≤ s)
    (i : Fin (k+1)) :
    π * weight 1 s 0 * (min (√k * bias a s) 1 / 4) ≤
      ∫ x, |tensorPartial (profile a s) (cellPartial 1 (profile a s)) i x -
        tensorPartial (reference s) (cellPartial 1 (reference s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have he := harmonic_lower (n := 0) (by decide) ha hb hs i
  simp only [coeff, if_true, one_mul, ← sub_mul, abs_mul, abs_of_pos (weight_pos s 0),
    integral_mul_const] at he
  refine (mul_le_mul_of_nonneg_left (product_lower hk ha hb s)
    (mul_pos pi_pos (weight_pos s 0)).le).trans (le_trans (le_of_eq ?_) he)
  unfold frequency
  ring

theorem single_lower (ha : 0 < a) (hb : a ≤ 1) (hs : 0 ≤ s) (i : Fin 1) :
    4 * π * bias a s ≤
      ∫ x, |tensorPartial (profile a s) (cellPartial 1 (profile a s)) i x -
        tensorPartial (reference s) (cellPartial 1 (reference s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have he := harmonic_lower (n := 1) (k := 0) (by decide) ha hb hs i
  simp [productDensity, coeff, abs_of_pos ha, abs_of_pos (weight_pos s 1), abs_mul] at he
  refine le_trans (le_of_eq ?_) he
  unfold bias frequency
  ring

end JabinWang.Checks.TwoModes
