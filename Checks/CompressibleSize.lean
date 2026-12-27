import Checks.CompressibleField

/-!
# Exact divergence size and a nonzero entropy source

The divergence reaches 4π² at the trough of the density. Its integral
against the particle marginal is strictly negative and balances the
Fisher information of the stationary particle solution.
-/

namespace JabinWang.Checks.Compressible
open MeasureTheory Real

theorem divergence_formula (x : Cell 2) :
    divergence x * profile x ^ 2 = -(π ^ 2) * (2 * cosinePotential 1 x + 1) := by
  have h := congrArg (· * profile x) (divergence_identity x)
  have he : (vertical x * cellPartial 1 profile x) * profile x =
      cellPartial 1 profile x ^ 2 := by
    rw [mul_right_comm, flux, sq]
  dsimp only at h
  rw [add_mul, he, profile_second, profile_vertical, mul_assoc] at h
  rw [profile_formula] at h ⊢
  unfold cosinePotential at *
  linear_combination h - π ^ 2 * Real.sin_sq_add_cos_sq (x 1 * (2 * π))

theorem divergence_bound (x : Cell 2) : |divergence x| ≤ 4 * π ^ 2 := by
  have hl : -1 ≤ cosinePotential 1 x := neg_one_le_cos _
  have hu : |2 * cosinePotential 1 x + 1| ≤ 4 * profile x ^ 2 := by
    rw [profile_formula, abs_le]
    constructor
    · nlinarith [sq_nonneg (cosinePotential 1 x + 1)]
    · nlinarith [sq_nonneg (cosinePotential 1 x + 1)]
  apply le_of_mul_le_mul_right _ (pow_pos (profile_pos x) 2)
  rw [← abs_of_nonneg (sq_nonneg (profile x)), ← abs_mul, divergence_formula,
    abs_mul, abs_neg, abs_of_nonneg (sq_nonneg π), abs_of_nonneg (sq_nonneg (profile x))]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg π)).trans_eq (by ring)

theorem divergence_trough : divergence (fun _ => 1 / 2) = 4 * π ^ 2 := by
  have h := divergence_formula (fun _ => 1 / 2)
  simp only [profile_formula, cosinePotential, show 1 / 2 * (2 * π) = π by ring, Real.cos_pi] at h
  linarith

theorem divergence_size : divergenceSize divergence = 4 * π ^ 2 := by
  have he : |divergence (fun _ => 1 / 2)| = 4 * π ^ 2 := by
    rw [divergence_trough, abs_of_nonneg (by positivity)]
  exact (bounded.size_of_max divergence_test.1.continuous (fun _ => 1 / 2)
    fun x => (divergence_bound x).trans_eq he.symm).trans he

theorem profile_expectation :
    (∫ x, profile x * cosinePotential 1 x ∂torusVolume 2) = 1 / 4 := by
  rw [profile, heat_expectation]
  norm_num [heatAmplitude]

theorem vertical_energy :
    (∫ x, cellPartial 1 profile x * cellPartial 1 profile x ∂torusVolume 2) = π ^ 2 / 2 := by
  have hh := (profile_test.partial 1).parts profile_test 1
  have hx (x : Cell 2) : cellPartial 1 (cellPartial 1 profile) x * profile x =
      -(2 * π ^ 2) * (profile x * cosinePotential 1 x) := by
    rw [profile_second]
    ring
  simp_rw [hx, integral_const_mul, profile_expectation] at hh
  linarith

theorem divergence_weighted :
    (∫ x, divergence x * profile x ∂torusVolume 2) ≤ -(π ^ 2 / 3) := by
  rw [divergence, vertical_test.parts profile_test]
  apply neg_le_neg
  have hi := (profile_test.partial 1).integrable_mul_right (profile_test.partial 1).integrable
  have hj := (profile_test.partial 1).integrable_mul_right vertical_test.integrable
  have hu : (∫ x, 2 / 3 * (cellPartial 1 profile x * cellPartial 1 profile x) ∂torusVolume 2) ≤
      ∫ x, vertical x * cellPartial 1 profile x ∂torusVolume 2 := by
    refine integral_mono (hi.const_mul _) hj fun x => ?_
    dsimp only
    rw [vertical, div_mul_eq_mul_div (cellPartial 1 profile x), le_div_iff₀ (profile_pos x), mul_right_comm]
    exact mul_le_of_le_one_left (mul_self_nonneg _) (by linarith [(profile_bounds x).2])
  rw [integral_const_mul, vertical_energy] at hu
  linarith

end JabinWang.Checks.Compressible
