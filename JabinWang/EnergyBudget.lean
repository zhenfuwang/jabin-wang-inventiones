import JabinWang.EnergySum
import JabinWang.EnergyScales

/-!
# Summing the dyadic costs with no loss in the number of levels
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q r a b A B C : ℝ}

theorem band_energy (hφ : PeriodicTest φ) (a : ℝ) (x : Cell d) :
    energy (band a 1 ∘ φ) x = (band a 1 (φ x)) ^ 2 +
      deriv (band a 1) (φ x) ^ 2 * lengthSq φ x := by
  simp only [energy,Function.comp_apply,lengthSq,band_partial hφ,mul_pow,Finset.mul_sum]

theorem energy_sum (hφ : PeriodicTest φ) (ha : 0 < a) (hb : ∀ t, |deriv step t| ≤ C)
    (x : Cell d) (n : ℕ) :
    ∑ j ∈ range n, energy (band (scale a j) 1 ∘ φ) x ≤ (2 + C ^ 2) * energy φ x := by
  simp only [band_energy hφ,sum_add_distrib,← sum_mul]
  refine (add_le_add (band_sq_sum ha _ _) (mul_le_mul_of_nonneg_right
    (slope_sq_sum ha hb _ _) (lengthSq_nonneg φ x))).trans ?_
  unfold energy
  nlinarith [lengthSq_nonneg φ x,mul_nonneg (sq_nonneg C) (sq_nonneg (φ x))]

theorem cost_sum (hφ : PeriodicTest φ) (ha : 0 < a) (hb : ∀ t, |deriv step t| ≤ C)
    (n : ℕ) :
    ∑ j ∈ range n, cost (band (scale a j) 1 ∘ φ) ≤ (2 + C ^ 2) * cost φ := by
  have hi (j) (_ : j ∈ range n) := energy_integrable (band_test hφ (scale a j) 1)
  unfold cost
  rw [← integral_finset_sum _ hi,← integral_const_mul]
  exact integral_mono (integrable_finset_sum _ hi) ((energy_integrable hφ).const_mul _)
    fun x => energy_sum hφ ha hb x n

theorem weight_sum (hp : Real.HolderConjugate r p)
    (hd : 1 < d) (hr : (d:ℝ)/2 ≤ r)
    (hφ : PeriodicTest φ) (ha : 0 < a) (hb : ∀ t, |deriv step t| ≤ C) (n : ℕ) :
    ∑ j ∈ range n, weight p φ (scale a j) ≤
      2 * a ^ 2 + 2 * fee d p * ((2 + C ^ 2) * cost φ) := by
  have hs := sum_decay (u := fun j => weight p φ (scale a j))
    (v := fun j => cost (band (scale a j) 1 ∘ φ)) (C := fee d p)
    (fun _ => weight_nonneg _ _ _) (fun j => by
      simp only [scale_succ]
      exact weight_step hp hd hr hφ (scale_pos ha j)) n
  simp only [scale_zero] at hs
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (weight_le hp.symm.pos _ _)
    (by norm_num)) (mul_le_mul_of_nonneg_left (cost_sum hφ ha hb n)
    (mul_nonneg (by norm_num) (fee_nonneg _ _))))

end EnergyTest

end

end JabinWang
