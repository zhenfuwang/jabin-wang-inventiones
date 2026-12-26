import JabinWang.PowerDivergence
import JabinWang.TorusRegularity
import JabinWang.CenterSolution
import JabinWang.KernelSolution
import JabinWang.MovingBalance

/-!
# Theorem 1 from the particle and mean-field equations

The two solutions are specified independently. Only the proof chooses
a near-minimizing split and introduces the centered interaction.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ}

/-- Definition 2 with a single space-time equation on the full
configuration space and the uncentered dissipation inequality (8). -/
structure SpaceTimeEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop
    extends KernelEntropyData ρ w e F f κ σN t where
  equation : SpaceTimeParticleEquation ρ e F κ σN t

/-- Recover both test classes. The reference density is absent here. -/
theorem SpaceTimeEntropySolution.tested
    {e : Fin d → E} (h : SpaceTimeEntropySolution ρ w e F f κ σN t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hκ : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F) :
    KernelEntropySolution ρ w e F f κ σN t := by
  have hi := kernelParticleDrift_time h.measurable h.nonneg h.mass he hn
    (kernelSplit_chosen hκ hd) hF h.current h.fisher h.gradient
  exact ⟨h.toKernelEntropyData, h.equation.joint,
    h.equation.moving ht he h.measurable h.nonneg h.mass hi⟩

/-- The estimate with the original Hessian growth coefficient. -/
def Theorem1Estimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (t σ σN c : ℝ) : Prop :=
    let P := kernelFields 0 0 (canonicalGrad r) (canonicalHess r)
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0)
    let A := (densityHessianSize r t).toReal
    let G := sobolevGradientBound d (referenceSize r P t A)
    let C := 16 * theorem1Constant d σ E₀ (divergenceCost σ σN (divergenceSize f)) c G
      ((d * d : ℕ) * A)
    let H₀ := particleEntropy (torusVolume d) (ρ 0) (r 0)
    let B := entropyUpperBound N H₀ C (kernelNorm κ) σ σN
    (∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s) ∧
    ∃ (v : ℝ → Cell d → ℝ) (q : ℝ → (Fin N → Cell d) → ℝ),
      ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ univ) ∧ JointLimit ρ q t ∧
      v 0 =ᵐ[volume] r 0 ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t),
        v s =ᵐ[volume] r s ∧ q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, (∀ x, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1 ∧
        Integrable (fun x => q s x * Real.log (q s x / productDensity N (v s) x))
          (Measure.pi fun _ => torusVolume d) ∧
        particleEntropy (torusVolume d) (q s) (v s) ≤ B s

/-- Quantitative propagation of chaos with the distributional kernel
acting on distinct particles in (6) and (8), and space-time testing in
(2). Both estimates use the entropy of the given initial laws. -/
theorem theorem1_particle
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (hH : densityHessianSize r t ≠ ∞)
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : KernelEntropySolution ρ w e F f κ σN t) :
    Theorem1Estimate ρ r κ f t σ σN c := by
  have hk := kernelSplit_chosen hκ hκ'
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have h := (kernelEntropySolution_iff ht.le e.orthonormal hk).mp hsol
  have hd := h.centered ht hc e.orthonormal hn hk hF hr (heq.toProducts ht.le hr)
  exact theorem1_spaceTime hN ht hσ hσN hc e hκ hκ' hF hr hH heq hd

/-- Theorem 1 with space-time weak formulations of (2) and (6).
The quantitative assumption on the Hessian is finiteness of its
linear growth rate in the spatial exponent. -/
theorem theorem1_with_hessian_growth
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (hH : densityHessianSize r t ≠ ∞)
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : SpaceTimeEntropySolution ρ w e F f κ σN t) :
    Theorem1Estimate ρ r κ f t σ σN c := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  exact theorem1_particle hN ht hσ hσN hc e hκ hκ' hF hr hH heq
    (hsol.tested ht.le e.orthonormal hn hκ hκ' hF.distributional.externalField.measurable)

/-- A single finite Sobolev exponent suffices. It can be supplied on
its own or as a member of a larger set of exponents. -/
theorem theorem1_of_exponent {S : Set ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : SpaceTimeEntropySolution ρ w e F f κ σN t) :
    FirstOrder.Estimate ρ r κ f t σ σN c := by
  obtain ⟨hd, A, hA⟩ := hr.data hp
  have hk := kernelSplit_chosen hκ hκ'
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have heq' := heq.toProducts ht.le hd
  have h := hsol.tested ht.le e.orthonormal hn hκ hκ' hF.distributional.externalField.measurable
  have hu := (kernelEntropySolution_iff ht.le e.orthonormal hk).mp h
  exact FirstOrder.of_distributional hN ht hσ hσN hc e hκ hκ' hF hd heq' hA hsol.gradient
    (hu.centered ht hc e.orthonormal hn hk hF hd heq')

/-- Theorem 1 with the reference in L∞ in time and W^{2,p} in space
for every finite p ≥ 1. The estimate holds almost everywhere for the
given densities and everywhere for the continuous representatives.
The constant involves only first-order norms of the reference. -/
theorem theorem1
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c)
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : SpaceTimeEntropySolution ρ w e F f κ σN t) :
    FirstOrder.Estimate ρ r κ f t σ σN c := by
  exact theorem1_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr (referenceExponent_mem d) heq hsol

end JabinWang
