import Checks.HeatTheorem
import Checks.HeatObservation
import JabinWang.Theorem1Stability

/-!
# Direct comparison for a nonzero singular interaction in an unbounded shear
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

namespace Checks.RelativeShear

variable {T σ τ M t : ℝ}

theorem uniqueness {r : ℝ → Cell 2 → ℝ} {c : ℝ} {S : Set ℝ} (ht : 0 < T)
    (hτ : 0 < τ) (hc : 0 < c) (hr : TorusReference r T c S)
    (hs : referenceExponent 2 ∈ S)
    (he : CompactFluxEquation lineKernel (shearField singularProfile) r shearBasis τ T)
    (h₀ : r 0 =ᵐ[torusVolume 2] heatProfile τ 0) :
    (¬ MemLp (shearField singularProfile) 2 (torusVolume 2)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] heatProfile τ t := by
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current 1).1
  have hu := heat_reference hτ T
  have hv := hu.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation hτ T)
  exact ⟨(singularShear_torusFlux hk τ T).2,(theorem1_uniqueness ht hτ hc
    (by norm_num : (0:ℝ) < 1/2) (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd hF hr hs he
    (hu.regularity ht.le) (referenceExponent_mem 2) hv h₀).1⟩

/-- The upper and lower bounds both have a quadratic diffusivity factor.
The common shear is outside L² and the convolution is nonzero. -/
theorem comparison (ht : 0 < T) (hτ : 0 < τ) (hσ : 0 < σ)
    (hτM : τ ≤ M) (hσM : σ ≤ M) (hs : t ∈ Icc 0 T) :
    let L := FirstOrder.size (heatProfile σ) T / (1 / 2)
    let A := RelativeFlow.growth lineKernel τ L
    let D := densityKL (torusVolume 2) (heatProfile τ t) (heatProfile σ t)
    (¬ MemLp (shearField singularProfile) 2 (torusVolume 2)) ∧
      0 < kernelConvolution lineKernel 0 (heatProfile τ t) 0 ∧
      ENNReal.ofReal (heatLower M t * (σ - τ)^2) ≤ D ∧
      D ≤ ENNReal.ofReal (RelativeFlow.response A t * (2 * viscosityRate σ τ L)) := by
  intro L A D
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current 1).1
  have hp := heat_reference hτ T
  have hq := heat_reference hσ T
  have hc : (0 : ℝ) < 1/2 := by norm_num
  have he := hp.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation hτ T)
  have he' := hq.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation hσ T)
  obtain ⟨u,v,hu,hv,h⟩ := theorem1_reference_bound ht hτ hc hc
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd hF (hp.regularity ht.le)
    (referenceExponent_mem 2) he (hq.regularity ht.le) (referenceExponent_mem 2) he'
  refine ⟨(singularShear_torusFlux hk τ T).2, heat_convolution_pos hτ hs.1, ?_, ?_⟩
  · have hl := heat_kl_lower (N := 1) one_pos hs.1 hσ hτ hσM hτM
    rwa [particleKL_tensor one_pos (ae_of_all _ fun x => hc.le.trans (hp.lower t hs x))
      (ae_of_all _ fun x => hc.trans_le (hq.lower t hs x)) (hp.mass t hs) (hq.mass t hs)] at hl
  have hzero : heatProfile τ 0 =ᵐ[torusVolume 2] heatProfile σ 0 :=
    ae_of_all _ fun x => by simp [heatProfile,heatAmplitude]
  have hub := (h t hs).1
  rw [hu.eq_of_continuous ht hp.smooth.continuous.continuousOn hu.agree hs,
    hv.eq_of_continuous ht hq.smooth.continuous.continuousOn hv.agree hs,
    hu.toReferenceVersion.initial_zero hv.toReferenceVersion ht.le hzero] at hub
  simpa [RelativeFlow.bound,D,A,L] using hub

end Checks.RelativeShear

end JabinWang
