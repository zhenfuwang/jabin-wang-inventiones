import Checks.VortexMoment
import Checks.HeatTheorem
import JabinWang.Theorem1Vortex
import JabinWang.VortexSquare

/-!
# Theorem 1 with a localized vortex and a moving heat profile

The shear field and both components of the interaction fail to lie
in L². The nonzero induced flow is tangent to the heat profile.
The example tests both the original distributional estimate and the
estimate for ordinary pair integrals on the entire closed interval.
-/

namespace JabinWang.Checks.VortexHeat
open MeasureTheory Real Set Vortex
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ} {σ σN t : ℝ}

theorem equation (hσ : 0 < σ) (t : ℝ) :
    PointwiseReferenceEquation K (shearField singularProfile) 0
      (heatProfile σ) shearBasis σ t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  have href := ((heat_reference hσ t).slice s).reflect x
  have hd : DivergenceFreeKernel K := (cutoff_correction 1).biot_divergence 1
  rw [heat_equation, hd _ href]
  simp [Fin.sum_univ_two, heat_horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, vertical hσ]

theorem estimate (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := heatProfile σ
    ¬ MemLp F 2 (torusVolume 2) ∧
    (∀ i, ¬ MemLp (cutoffKernel 1 i) 2 (torusVolume 2)) ∧
    CompactFluxEquation K F r shearBasis σ t ∧
    ClosedEntropySolution p 0 shearBasis F 0 K σN t ∧
    Theorem1 p r shearBasis F 0 K t σ σN (1 / 2) ∧
    FunctionFluxEquation (cutoffKernel 1) F r shearBasis σ t ∧
    FunctionEntropySolution p 0 shearBasis F 0 (cutoffKernel 1) 0 σN t ∧
    FunctionEstimate p r 0 shearBasis F 0 (cutoffKernel 1) 0 t σ σN (1 / 2) ∧
    ∀ s ∈ Icc 0 t, 0 < kernelConvolution K 0 (r s) point ∧
      0 < particleKL (torusVolume 2) (p s) (r s) ∧
      particleKL (torusVolume 2) (p s) (r s) ≤
        FirstOrder.extendedUpper p r K 0 t σ σN (1 / 2) s := by
  intro F p r
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hF := (singularShear_current N).1
  have hr := heat_reference hσ t
  have hR := cutoff_correction 1
  have hk : NegSobolev K := hR.biot_mem 1
  have hd : DivergenceFreeKernel K := hR.biot_divergence 1
  have heq := hr.compactFlux ht hk hd.div_mem shearBasis_orthonormal hF (equation hσ t)
  have hw := uniform_solenoidal_closed N ht (hσ.trans_le hσN) e hk hd hF
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hreg := hr.regularity ht.le
  have hh := theorem1_biot_savart (α := 1) hN ht hσ hσN hc e hR hF hreg heq
    ⟨0, hw.toCompactEntropySolution⟩
  have he := (functionFlux_iff_compact (hR.biot_integrable 1).density ht.le
    (hreg.data (referenceExponent_mem 2)).1).mpr heq
  have h0 : absoluteKL (Measure.pi fun _ : Fin N => torusVolume 2) (p 0) ≠ ∞ := by
    simp [p, absoluteKL, densityKL]
  have hs := (biotSavart_entropy_iff (α := 1) ht (hσ.trans_le hσN) e hR hF h0).mpr
    hw.toCompactEntropySolution
  have hfun := theorem1_biot_savart_functions hN ht hσ hσN hc e hR hF hreg he hs
  exact ⟨(singularShear_torusFlux hk σ t).2, fun i => hR.not_memLp one_ne_zero i le_rfl,
    heq, hw, hh, he, hs, hfun, fun s ht' => ⟨horizontal hσ s, heat_strict_kl hN hσ ht'.1,
      hfun.continuous ht hr.smooth.continuous.continuousOn
        (fun _ _ => by dsimp only [p]; exact continuousOn_const) s ht'⟩⟩

end JabinWang.Checks.VortexHeat
