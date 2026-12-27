import Checks.DiffusionGap
import Checks.LacunaryModes
import JabinWang.TensorDerivativeLower

/-!
# A lower bound from one derivative of a product of heat profiles
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}


theorem ordinary_test (hσ : 0 < σ) (s : ℝ) : PeriodicTest (heatProfile σ s) :=
  (heat_reference hσ s).slice s

theorem moment (hσ : 0 < σ) (s : ℝ) :
    (∫ x, cellPartial 1 (heatProfile σ s) x * Lacunary.sine 0 x ∂torusVolume 2) =
      -(π * heatAmplitude σ s) := by
  have he (x : Cell 2) :
      cellPartial 1 (Lacunary.sine 0) x = 2 * π * cosinePotential 1 x := by
    simp [Lacunary.sine_partial, Lacunary.wave, Lacunary.frequency, cosinePotential]
  rw [(ordinary_test hσ s).parts (Lacunary.sine_test 0)]
  simp only [he, mul_left_comm (heatProfile _ _ _) (2 * π), integral_const_mul, heat_expectation]
  ring

theorem derivative_test (hσ : 0 < σ) (hτ : 0 < τ) (s a b : ℝ) :
    π * |a * heatAmplitude τ s - b * heatAmplitude σ s| ≤
      ∫ x, |a * cellPartial 1 (heatProfile τ s) x - b * cellPartial 1 (heatProfile σ s) x|
        ∂torusVolume 2 := by
  let D := fun x => a * cellPartial 1 (heatProfile τ s) x - b * cellPartial 1 (heatProfile σ s) x
  have hp := ((ordinary_test hτ s).partial 1).integrable.const_mul a
  have hq := ((ordinary_test hσ s).partial 1).integrable.const_mul b
  have he : (∫ x, D x * Lacunary.sine 0 x ∂torusVolume 2) =
      -(π * (a * heatAmplitude τ s - b * heatAmplitude σ s)) := by
    simp only [D, sub_mul]
    rw [integral_sub ((Lacunary.sine_test 0).integrable_mul_right hp)
      ((Lacunary.sine_test 0).integrable_mul_right hq)]
    simp only [mul_assoc, integral_const_mul, moment hσ, moment hτ]
    ring
  have h : ‖∫ x, D x * Lacunary.sine 0 x ∂torusVolume 2‖ ≤ ∫ x, |D x| ∂torusVolume 2 := by
    refine norm_integral_le_of_norm_le (hp.sub hq).abs (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [he, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos pi_pos] at h
  exact h

theorem positive (hσ : 0 < σ) (hs : 0 ≤ s) (x : Cell 2) : 0 < heatProfile σ s x :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (heat_bounds hσ hs x).1

theorem mass (hσ : 0 < σ) (hs : 0 ≤ s) :
    (∫ x, heatProfile σ s x ∂torusVolume 2) = 1 :=
  (heat_reference hσ s).mass s (right_mem_Icc.mpr hs)

theorem tensor_test (hσ : 0 < σ) (hτ : 0 < τ) (hs : 0 ≤ s) (i : Fin (k+1)) :
    π * (∫ y, |productDensity k (heatProfile τ s) y * heatAmplitude τ s -
        productDensity k (heatProfile σ s) y * heatAmplitude σ s| ∂Measure.pi fun _ => torusVolume 2) ≤
      ∫ x, |tensorPartial (heatProfile τ s) (cellPartial 1 (heatProfile τ s)) i x -
        tensorPartial (heatProfile σ s) (cellPartial 1 (heatProfile σ s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have hp := ordinary_test hτ s
  have hq := ordinary_test hσ s
  exact tensorPartial_lower hp.integrable (positive hτ hs) hq.integrable (positive hσ hs)
    (hp.partial 1).integrable (hq.partial 1).integrable (derivative_test hσ hτ s) i

end Checks.DiffusionGradient

end JabinWang
