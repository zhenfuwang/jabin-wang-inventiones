import JabinWang.Theorem1PDE
import JabinWang.FluxEquivalence

/-!
# Theorem 1 with the reference equation in divergence form

The reference density is tested on the torus. Its weak spatial derivatives
and the normalization at positive times are recovered in the proof.
The particle law uses the centered distributional formulation of (6).
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ}

/-- The closed-interval estimate from the flux equation (2), Sobolev
bounds tested on the unit cell and a finite Hessian growth rate. -/
theorem theorem1_torus_flux
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (hH : densityHessianSize r t ≠ ∞)
    (heq : TorusFluxEquation κ F r e σ t) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0)
    let A := (densityHessianSize r t).toReal
    DistributionalEntropySolution ρ r w e P R σN t →
    Theorem1MaterialConclusion ρ r w e P R κ t σ σN E₀ (divergenceSize f) c
      (referenceSize r P t A) A := by
  intro W U P a R E₀ A hsol
  obtain ⟨M, hM, hs⟩ := hr.slab ht.le heq W U
  have hi := integrable_of_integral_eq_one hr.initial
  have htime := (torusFlux_iff_referenceTime ht.le (kernelSplit_chosen hκ hκ') hs
    e.orthonormal hF hr.periodic hi).mp heq
  exact theorem1_torus_pde hN ht hσ hσN hc e hκ hκ' hF
    (periodic_locallyIntegrable hr.periodic hi) (canonicalGrad r) (canonicalHess r)
    (canonicalGrad_measurable hr.measurable) (canonicalHess_measurable hr.measurable)
    ⟨M, hM, hs⟩ hH htime hsol

/-- Theorem 1 with arbitrary smooth space-time tests in (2). The bound
holds for the original densities at almost every time and for the selected
representatives at every time, with the same initial entropy. -/
theorem theorem1_spaceTime
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (hH : densityHessianSize r t ≠ ∞)
    (heq : SpaceTimeFluxEquation κ F r e σ t) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0)
    let A := (densityHessianSize r t).toReal
    DistributionalEntropySolution ρ r w e P R σN t →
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
        particleEntropy (torusVolume d) (q s) (v s) ≤ B s := by
  intro W U P a R E₀ A hsol G C H₀ B
  obtain ⟨v, Q, q, hv, _, hq, _, _, h₀, ha, hl, hb⟩ :=
    theorem1_torus_flux hN ht hσ hσN hc e hκ hκ' hF hr hH (heq.toProducts ht.le hr) hsol
  refine ⟨?_, v, q, hv.slab.continuous, hq, hv.initial, h₀, hv.agree.and ha, hl,
    fun s hs => ⟨(hv.density s hs).1, (hv.density s hs).2, hb s hs⟩⟩
  filter_upwards [hv.agree, ha, ae_restrict_mem measurableSet_Icc] with s hs hqs hst
  rw [← particleEntropy_congr_reference (ρ s) hs]
  refine le_trans (le_of_eq ?_) (hb s hst).2
  unfold particleEntropy normalizedRelativeEntropy
  refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
  filter_upwards [hqs] with x hx
  rw [hx]

end JabinWang
