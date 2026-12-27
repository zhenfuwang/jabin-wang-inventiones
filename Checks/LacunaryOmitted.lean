import Checks.LacunaryEntropy
import JabinWang.TensorObservation

/-!
# Entropy detected by an omitted Fourier mode
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


/-- The first omitted mode detects a genuine entropy error in each finite sum. -/
theorem omitted (m : ℕ) (τ t : ℝ) :
    (∫ x, truncation m τ t x * wave m x ∂torusVolume 2) = 0 := by
  have hi (i : ℕ) (_ : i ∈ Finset.range m) :
      Integrable (fun x => weight τ t i * wave i x * wave m x) (torusVolume 2) := by
    simp_rw [mul_assoc]
    exact ((test m).integrable_mul_right (test i).integrable).const_mul _
  simp only [truncation, add_mul, one_mul, Finset.sum_mul]
  rw [integral_add (test m).integrable (integrable_finset_sum _ hi), mean, zero_add,
    integral_finset_sum _ hi]
  refine Finset.sum_eq_zero fun i him => ?_
  simp only [mul_assoc, integral_const_mul, orthogonal (Finset.mem_range.mp him).ne, mul_zero]

theorem initial_lower {N : ℕ} (hN : 0 < N) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (m : ℕ) :
    ENNReal.ofReal (1 / 128 / 64^m) ≤
      particleKL (torusVolume 2) (productDensity N (truncation m τ 0)) (density σ 0) := by
  have hs := trunc_smooth hτ m 0
  have hr : Continuous (density σ 0) :=
    (continuous hσ).comp (f := fun x : Cell 2 => (0,x)) (continuous_const.prodMk continuous_id)
  have hp (x : Cell 2) : 0 < density σ 0 x :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (limits hσ 0 x).1
  have hw : Measurable (wave m) := (test m).1.continuous.measurable
  have hu := particleKL_tensor_observation hN
    (ae_of_all _ fun x => le_trans (by norm_num : (0:ℝ) ≤ 1/2)
      (trunc_bounds hτ le_rfl m x).1) (hs.mass 0 (by simp)) hp hr.measurable (mass hσ 0)
      hw (fun x => abs_cos_le_one _)
  rw [omitted, moment hσ] at hu
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) hu
  simp only [amplitude, gain, max_self, mul_zero, exp_zero, mul_one, zero_sub, neg_sq]
  rw [div_pow, mul_pow, ← pow_mul, mul_comm m, pow_mul,
    show ((1:ℝ)/8)^2 = 1/64 by norm_num, div_pow (1:ℝ) 64 m, one_pow]
  ring

end Checks.Lacunary

end JabinWang
