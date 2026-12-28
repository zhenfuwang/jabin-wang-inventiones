import Checks.Equation41
import JabinWang.SplitContinuous
import JabinWang.UniformRigidity

/-!
# A nonconstant solution with an exact singular norm
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Compression
noncomputable section


open Jump Waves

theorem sharp_line : frobeniusKernelNorm lineKernel = 1/2 := by
  refine le_antisymm ?_ (lineKernel_norm.symm.le.trans
    (kernelNorm_le_frobeniusKernelNorm lineKernel_mem lineKernel_solenoidal.div_mem))
  rw [frobeniusKernelNorm,lineKernel_solenoidal.frobenius_zero,add_zero]
  exact lineKernel_frobenius_size.norm_le

theorem jump_minimizer : FrobeniusSize (kernelDiv kernel) (1/2) := by
  obtain ⟨L,hL⟩ := bounded.vector_diagonal
  have hd : NegSobolev (kernelDiv kernel) := ⟨_,hL.div_size.choose_spec.size⟩
  exact divergence_norm ▸ hd.frobenius_attained

/-- The exact polynomial multiplier is 3/4. The drift is not square
integrable and the initial relative entropy is strictly positive. -/
theorem heat_split {N : ℕ} {T σ τ β : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hβ : 0 < β) (hle : β ≤ τ) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := heatProfile σ
    let M := splitConstant p r 0 T β (1/2)
    ¬ MemLp (shearField singularProfile) 2 (torusVolume 2) ∧
      ∀ s ∈ Icc 0 T,
        let H := particleKL (torusVolume 2) (p s) (r s)
        let U := ENNReal.ofReal (exp (M * (3/4) * s)) *
          (particleKL (torusVolume 2) (p 0) (r 0) + 1/N +
            ENNReal.ofReal (M * (1 + s * (5/4)) * |σ-τ|))
        0 < H ∧ H + 1/N ≤ U ∧ U < ∞ := by
  intro p r M
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current N).1
  have hr := heat_reference hσ T
  have hsol := uniform_solenoidal_closed N hT (hβ.trans_le hle) e hk lineKernel_solenoidal hF
  have heq := hr.compactFlux hT hk hd shearBasis_orthonormal hF (heat_line_equation hσ T)
  refine ⟨(lineKernel_theorem1 hN hT hσ).1,?_⟩
  intro s hs H U
  refine ⟨heat_strict_kl hN hσ hs.1,?_,?_⟩
  · have he := theorem1_split_continuous hN hT hβ hle e hk hd hF
      (by norm_num : (0:ℝ) < 1/2) (hr.regularity hT.le) heq ⟨0,hsol.toCompactEntropySolution⟩
      hr.curvature_finite hr.smooth.continuous.continuousOn (fun _ _ => continuousOn_const) hs
    dsimp only [splitUpper,shiftedKLUpper] at he
    rw [sharp_line,show (1:ℝ)/2 + (1/2)^2 = 3/4 by norm_num,
      show (1:ℝ) + (1/2)^2 = 5/4 by norm_num] at he
    exact he
  · have hi : particleKL (torusVolume 2) (p 0) (r 0) ≠ ∞ := heat_finite_kl hN hσ le_rfl
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hi.lt_top,ENNReal.div_lt_top ENNReal.one_ne_top
        (by exact_mod_cast hN.ne')⟩,ENNReal.ofReal_lt_top⟩)

end
end Checks.Compression
end JabinWang
