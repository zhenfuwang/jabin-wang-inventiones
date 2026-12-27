import Checks.TwoModesDensity

/-!
# Two independent scalar tests for the derivative
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem cosine_moment (hn : n ∈ Finset.range 2) (a s : ℝ) :
    (∫ x, profile a s x * wave n x ∂torusVolume 2) = coeff a s n / 2 := by
  have hi (j : ℕ) (_ : j ∈ Finset.range 2) :=
    ((test n).integrable_mul_right (test j).integrable).const_mul (coeff a s j)
  simp only [profile, add_mul, one_mul, Finset.sum_mul, mul_assoc]
  rw [integral_add (test n).integrable (integrable_finset_sum _ hi), mean, zero_add,
    integral_finset_sum _ hi, Finset.sum_eq_single_of_mem n hn]
  · rw [integral_const_mul, second]
    ring
  · intro j _ hj
    rw [integral_const_mul, orthogonal hj, mul_zero]

theorem sine_moment (hn : n ∈ Finset.range 2) (ha : 0 ≤ a) (hb : a ≤ 1) (s : ℝ) :
    (∫ x, cellPartial 1 (profile a s) x * sine n x ∂torusVolume 2) =
      -(frequency n / 2 * coeff a s n) := by
  rw [(profile_test ha hb s).parts (sine_test n)]
  simp only [sine_partial, mul_left_comm (profile _ _ _) (frequency n), integral_const_mul,
    cosine_moment hn]
  ring

/-- The first test reads the common harmonic. The second test detects
the perturbation even when just one label is observed. -/
theorem derivative_test (hn : n ∈ Finset.range 2) (ha : 0 ≤ a) (hb : a ≤ 1) (s u v : ℝ) :
    frequency n / 2 * |u * coeff a s n - v * coeff 0 s n| ≤
      ∫ x, |u * cellPartial 1 (profile a s) x - v * cellPartial 1 (reference s) x|
        ∂torusVolume 2 := by
  have hp := ((profile_test ha hb s).partial 1).integrable.const_mul u
  have hq := ((profile_test le_rfl zero_le_one s).partial 1).integrable.const_mul v
  let D := fun x => u * cellPartial 1 (profile a s) x - v * cellPartial 1 (profile 0 s) x
  have he : (∫ x, D x * sine n x ∂torusVolume 2) =
      -(frequency n / 2 * (u * coeff a s n - v * coeff 0 s n)) := by
    simp only [D, sub_mul]
    rw [integral_sub ((sine_test n).integrable_mul_right hp)
      ((sine_test n).integrable_mul_right hq)]
    simp only [mul_assoc, integral_const_mul, sine_moment hn ha hb,
      sine_moment hn le_rfl zero_le_one]
    ring
  have h : ‖∫ x, D x * sine n x ∂torusVolume 2‖ ≤ ∫ x, |D x| ∂torusVolume 2 := by
    refine norm_integral_le_of_norm_le (hp.sub hq).abs (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [he, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (half_pos (frequency_pos n))] at h
  exact h

end JabinWang.Checks.TwoModes
