import Checks.TwoModesDensity
import JabinWang.PeriodicComparison
import JabinWang.TensorTiltLower

/-!
# Detecting a tilt by a half-period translation
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem weight_pos (s : ℝ) (n : ℕ) : 0 < weight 1 s n :=
  mul_pos (gain_pos n) (exp_pos _)

theorem weight_anti (n : ℕ) (hs : s ≤ T) : weight 1 T n ≤ weight 1 s n := by
  unfold weight
  apply mul_le_mul_of_nonneg_left _ (gain_pos n).le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (by rw [mul_one]; exact neg_nonpos.mpr (sq_nonneg _)))

theorem centered (n : ℕ) : CenteredMode (torusVolume 2) (wave n) :=
  ⟨(test n).1.continuous.measurable, fun _ => abs_cos_le_one _, mean n, by
    simpa only [sq] using second n⟩

noncomputable def half : Cell 2 := fun _ => 1/2

theorem shift_zero (x : Cell 2) : wave 0 (x + half) = -wave 0 x := by
  have he : (x + half) 1 * frequency 0 = x 1 * frequency 0 + π := by
    simp only [Pi.add_apply, half, frequency, pow_zero]
    ring
  exact (congrArg cos he).trans (cos_add_pi _)

theorem shift_one (x : Cell 2) : wave 1 (x + half) = wave 1 x := by
  have he : (x + half) 1 * frequency 1 = x 1 * frequency 1 + (2:ℤ) * (2 * π) := by
    simp only [Pi.add_apply, half, frequency, pow_one, Int.cast_ofNat]
    ring
  exact (congrArg cos he).trans (cos_add_int_mul_two_pi _ _)

theorem scalar_comparison (ha : 0 ≤ a) (hb : a ≤ 1) (s u v : ℝ) :
    (∫ x, |u * tilt (wave 1) (bias a s) x - v * 1| ∂torusVolume 2) ≤
      ∫ x, |u * profile a s x - v * reference s x| ∂torusVolume 2 := by
  have ht := periodic_linear_combination (profile_test ha hb s) (profile_test le_rfl zero_le_one s)
    u v
  have hi := ((((centered 1).tilted (bias a s)).integrable (torusVolume 2)).const_mul u).sub
    (integrable_const (v * 1))
  refine ht.half_sum_le hi half fun x => ?_
  have he : 2 * (u * tilt (wave 1) (bias a s) x - v * 1) =
      (u * profile a s x - v * profile 0 s x) +
      (u * profile a s (x + half) - v * profile 0 s (x + half)) := by
    simp only [tilt, bias, profile_eq, shift_zero, shift_one]
    ring
  simpa only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] using
    (congrArg abs he).le.trans (abs_add_le _ _)

/-- Averaging each variable with its translate erases the common
harmonic and leaves the perturbation unchanged. -/
theorem product_lower (hk : 0 < k) (ha : 0 < a) (hb : a ≤ 1) (s : ℝ) :
    min (√k * bias a s) 1 / 4 ≤
      ∫ x, |productDensity k (profile a s) x - productDensity k (reference s) x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have hp := (profile_test ha.le hb s).integrable
  have hq : Integrable (reference s) (torusVolume 2) :=
    (profile_test le_rfl zero_le_one s).integrable
  have hi := ((centered 1).tilted (bias a s)).integrable (torusVolume 2)
  have h := tensor_l1_comparison hi (integrable_const (1:ℝ)) hp hq
    (scalar_comparison ha.le hb s) k 1 1
  refine ((centered 1).tensor_lower_all hk (show 0 < bias a s from
    mul_pos ha (weight_pos s 1))).trans ?_
  simpa [productDensity] using h

end JabinWang.Checks.TwoModes
