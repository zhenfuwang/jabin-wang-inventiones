import JabinWang.VortexChaos
import Checks.VortexHeat
import Checks.GibbsTheorem

/-!
# A nonuniform product law evolving under the singular vortex interaction
-/

namespace JabinWang
namespace Checks.VortexHeat
open MeasureTheory Set Filter Real Vortex
open scoped ENNReal Topology

variable {σ T : ℝ}

theorem zero_field_equation (hσ : 0 < σ) (T : ℝ) :
    PointwiseReferenceEquation K 0 0 (heatProfile σ) shearBasis σ T := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  have href := ((heat_reference hσ T).slice s).reflect x
  have hd : DivergenceFreeKernel K := (cutoff_correction 1).biot_divergence 1
  rw [heat_equation,hd _ href]
  simp [Fin.sum_univ_two,heat_horizontal,vertical hσ]

/-- The induced velocity is nonzero and the interaction fails to be
square integrable. The comparison uses the actual moving heat profile
at every time and applies to all choices of the observed labels. -/
theorem product_chaos (hσ : 0 < σ) (hT : 0 < T) :
    let r := heatProfile σ
    let C := exp (FirstOrder.quadraticGrowth K σ (1 / 2) (FirstOrder.size r T) * T) - 1
    (∀ i, ¬ MemLp (cutoffKernel 1 i) 2 (torusVolume 2)) ∧
    (∀ s ∈ Icc 0 T, 0 < kernelConvolution K 0 (r s) point) ∧
    ∃ ρ : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ,
      (∀ N, 0 < N →
        (∃ w, Proposition1Solution (productDensity N (r 0)) (ρ N) w shearBasis 0 0 K σ σ T ∧
          FunctionEntropySolution (ρ N) w shearBasis 0 0 (cutoffKernel 1) 0 σ T) ∧
        intervalKL (ρ N) r T ≤ ENNReal.ofReal (C / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) r T ≤
          ENNReal.ofReal (sqrt (2 * k * C) / sqrt N)) ∧
      (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) r T) atTop (𝓝 0)) := by
  intro r C
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hr := heat_reference hσ T
  have hR := cutoff_correction 1
  have hk : NegSobolev K := hR.biot_mem 1
  have hF := zero_field shearBasis
  have heq := hr.compactFlux hT hk (hR.biot_divergence 1).div_mem shearBasis_orthonormal hF
    (zero_field_equation hσ T)
  have hreg := hr.regularity hT.le
  have hf := (functionFlux_iff_compact (hR.biot_integrable 1).density hT.le
    (hreg.data (referenceExponent_mem 2)).1).mpr heq
  obtain ⟨v,ρ,h,hu,hm⟩ := corollary1_biot_savart hT hσ (by norm_num : (0 : ℝ) < 1 / 2)
    e hR hF MemLp.zero hreg hf
  have he := h.continuous_estimates hr.smooth.continuous.continuousOn
  refine ⟨fun i => hR.not_memLp one_ne_zero i le_rfl, fun s _ => horizontal hσ s, ρ,
    fun N hn => ⟨h.vortex_solution e hR hF hn hσ,(he N).1.trans_le (hu N hn).2.1,
      fun k hp => ((he N).2 k).trans_le ((hu N hn).2.2 k hp)⟩, ?_⟩
  intro m hp hl
  exact (hm m hp hl).congr' (Eventually.of_forall fun N => ((he N).2 (m N)).symm)

end Checks.VortexHeat

end JabinWang
