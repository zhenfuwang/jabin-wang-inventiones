import JabinWang.Theorem1Kernel
import JabinWang.SingularReference
import JabinWang.SobolevConvolution
import JabinWang.FirstOrderSize

/-!
# Theorem 1 for a bounded external field

The kernel and its divergence are specified by the two negative Sobolev
hypotheses in Definition 1. Both potentials are constructed from those
hypotheses. The input derivatives are the time derivative, the spatial
gradient and the spatial Hessian of the reference density, and the weak
particle gradient in (8). The external field bound does not enter the
constant in the entropy estimate.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r a : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN E₀ D c M A : ℝ}

/-- The estimate at every time on the closed slab. The two weak equations
use the same potentials and the same version of the external divergence.
The finite Hessian slope is the quantitative parameter in the paper.
The additional essential bound on F supplies the transport estimate. -/
theorem theorem1_negativeSobolev
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (he : Orthonormal ℝ e)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : ExternalField F f e D) (hb : ∃ B : ℝ, ∀ᵐ x ∂volume, ‖F x‖ ≤ B)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hi : LocallyIntegrable (r 0) volume) (ha : Measurable (Function.uncurry a))
    (htime : ReferenceTimeEquation r a t)
    (g : ℝ → Fin d → Cell d → ℝ) (H : ℝ → Fin (d * d) → Cell d → ℝ)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => H z.1 k z.2)) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U g H
    let R := singularReference F f D W U r a P e
    SobolevSlab r P t c M → HessianSlope P t A →
    (∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      a q x + ((∑ j, ⟪F x + ∑ i, kernelConvolution κ i (r q) x • e i, e j⟫ * g q j x) +
        r q x * (f x + kernelConvolution (kernelDiv κ) () (r q) x)) =
        σ * ∑ j, H q (finProdFinEquiv (j, j)) x) →
    SingularEntropySolution ρ r w e P R σN t →
    Theorem1Conclusion ρ r w e P R κ t σ σN E₀ D c (referenceSize r P t A) A := by
  intro W U P R hr hH heq hsol
  have hk : KernelSplit κ W U (4 * kernelNorm κ) := kernelSplit_chosen hκ hκ'
  obtain ⟨hm, hr'⟩ := hr.intrinsic hM hH
  have hpde : SlicedEquation r P R e σ t := by
    apply hk.slicedEquation he hF hD hb hr' hm ha hg hh
    filter_upwards [hr.spatial, heq] with q hq hqe
    filter_upwards [hqe] with x hx
    obtain ⟨hv, hd⟩ := hk.convolution_eq hq e x
    rw [hv, hd] at hx
    exact hx
  refine theorem1_kernel hN ht hσ hσN hE hD hc hm hA he hk (fun _ => rfl) (fun _ => rfl)
    hr' hi hH h₀ (fun _ _ => boundedDiv_bound f hD) hsol htime hpde (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
    particleLaw_finite hsol.measurable hsol.nonneg (fun q hq => hsol.mass q (Icc_subset_Icc_right hs.2 hq))
  exact hk.lift_memLp he hr' hm (R := R) (ae_of_all _ fun _ => rfl) hb
    (hk.drift_measurable hF hr.measurable hg) ρ hs

end JabinWang
