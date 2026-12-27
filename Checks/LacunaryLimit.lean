import Checks.LacunaryTheorem
import JabinWang.GrowingMarginals

/-!
# Uniform chaos for growing marginals of the lacunary example
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


variable {ν : ℕ → ℝ} {θ S : ℝ}

theorem limit (hT : 0 < T) (hσ : 0 < σ) (hθ : 0 < θ) (hS : 0 ≤ S)
    (hle : ∀ N, 0 < N → θ ≤ ν N) (hdiff : ∀ N, 0 < N → (σ - ν N)^2 ≤ S / N) :
    let p := fun N => particles T (ν N) N
    Tendsto (fun N => intervalKL (p N) (density σ) T) atTop (𝓝 0) ∧
    (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
      Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => intervalMarginalError (m N) (p N) (density σ) T) atTop (𝓝 0)) ∧
    (∀ w : ∀ N, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (p N) (w N) shearBasis
        (shearField singularProfile) 0 lineKernel (ν N) T) →
      Tendsto (fun N => fisherIntegral (p N) (w N) shearBasis (density σ) T) atTop (𝓝 0)) := by
  intro p
  have hu (N) (hn : 0 < N) := rate hT hσ hθ (hle N hn) hS hn (hdiff N hn)
  have hz (L : ℝ) : Tendsto (fun N : ℕ => L / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨?_,fun m hp hm => ?_,fun w hw => ?_⟩
  · have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hz (rateConstant T σ θ S))
    rw [ENNReal.ofReal_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (hu N hn).1
  · refine tendsto_of_marginal_rate (C := rateConstant T σ θ S) ?_ hm
    filter_upwards [eventually_gt_atTop 0, hp] with N hn hk
    exact (hu N hn).2.1 (m N) hk
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hz (4 * fisherRateConstant (density σ) lineKernel T (1/2) θ (8/49) S / θ))
      (Eventually.of_forall fun _ => fisherIntegral_nonneg _ _ _ _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (hu N hn).2.2 _ (hw N hn) T (right_mem_Icc.mpr hT.le)

end Checks.Lacunary

end JabinWang
