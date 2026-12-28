import JabinWang.ShearComparison
import JabinWang.TestGradient

/-!
# Uniform first derivatives of regularized power tests
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {c : Cell m}

def gradientFactor (m : ℕ) := Real.sqrt (2 * k ^ 2 * distanceFactor m)

theorem shifted_partial_bound (δ : ℝ) (i : Fin m) {y : Cell m} (hy : y ∈ testCell m) :
    |cellPartial i (shifted δ) y| ≤ gradientFactor m * radius y := by
  have hm : 0 < m := Fin.pos i
  have h := (show cellPartial i (shifted δ) y ^ 2 ≤ squareGrad (shifted δ) y from
    Finset.single_le_sum (f := fun j => cellPartial j (shifted δ) y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (shifted_grad δ y)
  have hc := h.trans (mul_le_mul_of_nonneg_left (square_upper hy) (by positivity))
  rw [← mul_assoc] at hc
  have hp := factor_pos hm
  simpa only [gradientFactor, Real.sqrt_mul (show 0 ≤ 2 * k ^ 2 * distanceFactor m by
    positivity),Real.sqrt_sq (radius_nonneg y)] using Real.abs_le_sqrt hc

theorem barrier_partial_bound (hδ : 0 < δ) (hs : 0 ≤ s) (i : Fin m) {y : Cell m}
    (hy : y ∈ testCell m) (hp : 0 < radius y) :
    ‖cellPartial i (barrier δ s) y‖ ≤ s * gradientFactor m * power (2 * s + 1) y := by
  have he : power (2 * (s + 1)) y * radius y = power (2 * s + 1) y := by
    rw [power,power,← Real.rpow_add_one hp.ne']
    ring_nf
  rw [barrier_partial hδ,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_nonneg hs,abs_mul,abs_of_pos (barrier_pos hδ _ _)]
  have hb := barrier_le hδ.le (add_nonneg hs zero_le_one) hy hp
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hb (shifted_partial_bound δ i hy) (abs_nonneg _) (power_nonneg _ _)) hs).trans_eq ?_
  rw [← he]
  ring

end

end Shear

end JabinWang
