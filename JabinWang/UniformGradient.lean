import JabinWang.Theorem1MarginalFisher

/-!
# A sharper derivative estimate for the uniform reference

The canonical score vanishes pointwise. Hence there is no contribution
from the density error to the unweighted derivative estimate. The largest
single derivative is controlled independently of the marginal order.
-/

namespace JabinWang
open MeasureTheory Set Real Filter ContinuousLinearMap
open scoped ENNReal

variable {d k N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {t c B I : ℝ}

theorem partialVersion_const (a : ℝ) (v : Cell d) (s : ℝ) (x : Cell d) :
    partialVersion (fun _ _ => a) v s x = 0 := by
  have ha (n : ℕ) : partialAverage (fun _ _ => a) v n s x = 0 := by
    have hm : mollify volume (smallBump (Cell d) n) (fun _ => a) = fun _ => a := by
      funext y
      rw [mollify, convolution_def]
      simp only [lsmul_apply, smul_eq_mul, integral_mul_const, ContDiffBump.integral_normed, one_mul]
    rw [partialAverage, ← fderiv_mollify _ continuous_const.locallyIntegrable, hm]
    simp
  unfold partialVersion
  simp_rw [ha]
  exact tendsto_const_nhds.limsup_eq

theorem canonicalScore_uniform (e : Fin d → E) (i : Fin N) (z : ℝ × (Fin N → Cell d)) :
    canonicalScore N e (fun _ _ => 1) i z = 0 := by
  simp [canonicalScore, InteractionFields.referenceScore, kernelFields, canonicalGrad, partialVersion_const]

theorem tensorGradient_uniform (e : Fin d → E) (i : Fin N) :
    tensorGradient N e (fun _ _ => 1) i = 0 := by
  funext z
  simp [tensorGradient, canonicalScore_uniform]

theorem GradientSlab.derivative_uniform (h : GradientSlab ρ w e t) (ht : 0 ≤ t) (i : Fin N) :
    eLpNorm (w i - tensorGradient N e (fun _ _ => 1) i)
        1 (configurationMeasure (torusVolume d) N t) ≤
      ENNReal.ofReal (√t * √(coordinateInformation ρ w e (fun _ _ => 1) t i)) := by
  have hi : Integrable (fun z => fisherCost (Function.uncurry ρ z) (w i z) (0 : E))
      (configurationMeasure (torusVolume d) N t) := by
    simp only [fisherCost_zero]
    exact h.fisher.fisher i
  have he := ((h.data i).residual_le (b := fun _ => 0) hi).2
  simp only [smul_zero, sub_zero, Function.uncurry, h.probability.integral_eq_time ht] at he
  rw [tensorGradient_uniform, sub_zero, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (h.data i).gradient]
  simp only [coordinateInformation, coordinateCost, canonicalScore_uniform]
  exact ENNReal.ofReal_le_ofReal he

theorem MarginalGradientEstimates.uniform_derivative
    (h : MarginalGradientEstimates ρ w e (fun _ _ => 1) t c)
    (hex : ExchangeableOn ρ t) (ht : 0 ≤ t) (hi : fisherIntegral ρ w e (fun _ _ => 1) t ≤ I) :
    marginalDerivativeError k w e (fun _ _ => 1) t ≤ ENNReal.ofReal (√t * √I) := by
  refine iSup₂_le fun a i => ((h.marginal a).derivative_uniform ht i).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((h.coordinate hex a i t (right_mem_Icc.mpr ht)).trans hi)) (Real.sqrt_nonneg _))

theorem MarginalGradientEstimates.uniform_sobolev
    (h : MarginalGradientEstimates ρ w e (fun _ _ => 1) t c)
    (hex : ExchangeableOn ρ t) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hb : essentialMarginalError k ρ (fun _ _ => 1) t ≤ ENNReal.ofReal B)
    (hi : fisherIntegral ρ w e (fun _ _ => 1) t ≤ I) :
    marginalSobolevError k ρ w e (fun _ _ => 1) t ≤ ENNReal.ofReal (t * B + k * (√t * √I)) := by
  refine (marginalSobolevError_le h.joint.probability ht (h.reference k).probability hB hb).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ENNReal.ofReal_natCast]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.uniform_derivative hex ht hi) (zero_le _))

end JabinWang
