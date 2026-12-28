import Checks.LacunaryTheorem
import JabinWang.Lemma2Solenoidal

/-!
# Testing Lemma 2 with a line distribution and without second derivatives
-/

namespace JabinWang
open MeasureTheory Set Filter Inviscid

namespace Checks

/-- The off-diagonal sum is empty even before taking the limit.
The value of the regularized kernel on the diagonal is irrelevant. -/
theorem one_action {d : ℕ} {ι : Type*} (μ : Measure (ℝ × (Fin 1 → Cell d)))
    (A : CellAction d ι) (a : ι) (i : Fin 1) (b : ℝ × (Fin 1 → Cell d) → ℝ) :
    particleAction μ A a i b = 0 := by
  have he : Finset.univ.erase i = ∅ := by
    ext l
    simp [Subsingleton.elim l i]
  unfold particleAction
  simp only [pairRow,he,Finset.sum_empty,zero_div]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

/-- Removing self-interaction leaves the entire reference convolution. -/
theorem one_divergence {d : ℕ} (μ : Measure (ℝ × (Fin 1 → Cell d)))
    (κ : KernelDistribution d) (r : Cell d → ℝ) :
    divergenceDifference μ κ r =
      -(∫ z, kernelConvolution (kernelDiv κ) () r (z.2 0) ∂μ) := by
  simp [divergenceDifference,one_action]

namespace Lacunary

variable {N : ℕ} {T σ : ℝ}

/-- The velocity kernel has no integrable representative. The reference
has no uniform second derivative bound up to time zero. The estimate
still retains the entire relative Fisher term. -/
theorem signed_comparison (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) :
    let p := particles T σ N
    IntervalIntegrable (interactionVelocity p lineKernel (density σ)) volume 0 T ∧
      ∃ w, GradientSlab p w shearBasis T ∧ RelativeFisherData p w shearBasis (density σ) T ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T),
        particleEntropy (torusVolume 2) (p s) (density σ s) + σ * fisherIntegral p w shearBasis
            (density σ) s ≤ particleEntropy (torusVolume 2) (p 0) (density σ 0) -
          (∫ t in (0:ℝ)..s, interactionVelocity p lineKernel (density σ) t) := by
  have hu := data hN hT hσ σ
  exact lemma2_solenoidal hN hT hσ (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem
    lineKernel_solenoidal (singularShear_current N).1
    (ne_of_lt (lt_of_le_of_lt hu.2.2 ENNReal.ofReal_lt_top)) hu.1 (by norm_num)
    (reference hσ.le T) (equation hσ.le hT.le).compact

end Lacunary
end Checks

end JabinWang
