import Checks.LinePressure

/-!
# The nonzero Hessian of the vertical reference mode
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Compression
noncomputable section


open Jump Waves

variable {σ s : ℝ}

theorem slope (σ s : ℝ) (j : Fin 2) (x) :
    |cellPartial j (heatProfile σ s) x| ≤ heatAmplitude σ s * k := by
  have ha := heatAmplitude_pos σ s
  have hk := k_pos
  fin_cases j
  · change |cellPartial 0 (heatProfile σ s) x| ≤ _
    rw [heat_horizontal,Pi.zero_apply,abs_zero]
    positivity
  · change |cellPartial 1 (heatProfile σ s) x| ≤ _
    rw [heat_vertical]
    change |-heatAmplitude σ s * k * sine 1 x| ≤ _
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos hk]
    exact mul_le_of_le_one_right (by positivity) (sine_bound 1 x)

theorem curvature (σ s : ℝ) (x : Cell 2) :
    hessianLength (cellHessian (heatProfile σ s)) x =
      heatAmplitude σ s * k ^ 2 * |cosine 1 x| := by
  have he : cellPartial 1 (heatProfile σ s) = (-heatAmplitude σ s * k) • sine 1 :=
    heat_vertical σ s
  have hz (j : Fin 2) : cellPartial j (0 : Cell 2 → ℝ) x = 0 := by simp [cellPartial]
  have ha := heatAmplitude_pos σ s
  unfold hessianLength
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fin.sum_univ_two,cellHessian,Equiv.symm_apply_apply,heat_horizontal,hz,
    he,(sine_test (1 : Fin 2)).partial_smul,Pi.smul_apply,smul_eq_mul,sine_partial,
    show (1 : Fin 2) ≠ 0 by decide,↓reduceIte,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero]
  rw [Real.sqrt_sq_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos k_pos,abs_neg,abs_of_pos ha]
  ring

theorem curvature_peak (σ s : ℝ) :
    hessianLength (cellHessian (heatProfile σ s)) 0 = heatAmplitude σ s * k ^ 2 := by
  simp [curvature,cosine]

theorem curvature_bound (σ s : ℝ) (x) :
    hessianLength (cellHessian (heatProfile σ s)) x ≤ heatAmplitude σ s * k ^ 2 := by
  rw [curvature]
  exact mul_le_of_le_one_right (mul_nonneg (heatAmplitude_pos σ s).le (sq_nonneg _))
    (cosine_bound 1 x)

end
end Checks.Compression
end JabinWang
