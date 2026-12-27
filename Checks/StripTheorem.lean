import Checks.StripCollision
import Checks.HeatTheorem
import JabinWang.Theorem1Applications

/-!
# Theorem 1 for a discontinuous Hamiltonian and a singular shear

A moving heat profile detects both collision surfaces. Its mean velocity
is nonzero but tangent to its level sets. The constant joint density
solves the full particle equation, with strictly positive relative
entropy against the moving reference.
-/

namespace JabinWang.Checks.StripCollision
open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ} {σ σN t : ℝ}

theorem convolution (hσ : 0 < σ) (s : ℝ) :
    kernelConvolution K 0 (heatProfile σ s) 0 = 2 * heatAmplitude σ s := by
  have hr := (heat_reference hσ s).slice s
  have hj : symplecticEntry (n := 1) 0 1 = 1 := rfl
  rw [mem.convolution_test hr, action _ (hr.reflect 0), hj]
  simp [heatProfile, cosinePotential]
  ring

theorem equation (hσ : 0 < σ) (t : ℝ) :
    PointwiseReferenceEquation K (shearField singularProfile) 0
      (heatProfile σ) shearBasis σ t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  have href := ((heat_reference hσ t).slice s).reflect x
  have hz : K 1 (fun y => heatProfile σ s (x - y)) = 0 := by
    rw [action _ href, show symplecticEntry (n := 1) 1 1 = 0 from rfl, zero_mul]
  rw [heat_equation, divergence _ href]
  simp [Fin.sum_univ_two, heat_horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, hz]

theorem estimate (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := heatProfile σ
    CompactFluxEquation K F r shearBasis σ t ∧
    ClosedEntropySolution p 0 shearBasis F 0 K σN t ∧
    Theorem1 p r shearBasis F 0 (hamiltonianKernel (n := 1) H) t σ σN (1 / 2) ∧
    ∀ s ∈ Icc 0 t, 0 < kernelConvolution K 0 (r s) 0 ∧
      0 < particleKL (torusVolume 2) (p s) (r s) ∧
      particleKL (torusVolume 2) (p s) (r s) ≤
        FirstOrder.extendedUpper p r K 0 t σ σN (1 / 2) s := by
  intro F p r
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hF := (singularShear_current N).1
  have hr := heat_reference hσ t
  have heq := hr.compactFlux ht mem divergence.div_mem shearBasis_orthonormal hF (equation hσ t)
  have hw := uniform_solenoidal_closed N ht (hσ.trans_le hσN) e mem divergence hF
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hh := theorem1_collision (M := M) hN ht hσ hσN hc e level_integrable
    (fun _ _ => continuous_const) skew hF (hr.regularity ht.le) heq ⟨0, hw.toCompactEntropySolution⟩
  refine ⟨heq, hw, ?_, fun s hs => ⟨?_, heat_strict_kl hN hσ hs.1, ?_⟩⟩
  · rw [← hamiltonian]
    exact hh
  · rw [convolution hσ]
    exact mul_pos (by norm_num) (heatAmplitude_pos _ _)
  · exact hh.continuous ht hr.smooth.continuous.continuousOn (fun _ _ => continuousOn_const) s hs

end JabinWang.Checks.StripCollision
