import Checks.HeatTensors
import JabinWang.FisherRigidity
import JabinWang.FisherChaos

/-!
# Evolution of scores in the singular shear example

For a single moving particle flow, test the Fisher estimate at every
positive reference diffusivity. In the matching case both the score
and the full defect are identified.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

variable {N : ℕ} {t τ : ℝ}

theorem heat_fisher (hN : 0 < N) (ht : 0 < t) (hτ : 0 < τ) :
    let p := heatParticles N τ t
    let m := Measure.pi (fun _ : Fin N => torusVolume 2)
    ∃ q w, EndpointSolution p q w shearBasis (shearField singularProfile) 0 0 τ t ∧
      (∀ s ∈ Icc 0 t, entropyDefect q w 0 0 τ s = 0 ∧
        fisherIntegral p w shearBasis (heatProfile τ) s = 0) ∧
      (∀ i, densityScore p w i =ᵐ[particleLaw m p t] canonicalScore N shearBasis (heatProfile τ) i) ∧
      ∀ σ : ℝ, 0 < σ → ∀ s ∈ Icc 0 t,
        let L := (2 : ℝ) * (FirstOrder.size (heatProfile σ) t / (1 / 2))
        τ / 2 * fisherIntegral p w shearBasis (heatProfile σ) s ≤ viscosityRate σ τ L * s := by
  intro p m
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk : NegSobolev (0 : KernelDistribution 2) := NegSobolev.zero
  have hd := (DivergenceFreeKernel.zero (d := 2)).div_mem
  have hF := (singularShear_current N).1
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨w₀, hw₀⟩ := heatParticles_solution N ht hτ
  have hf (σ : ℝ) (hσ : 0 < σ) := (heat_reference hσ t).compactFlux ht hk hd
    shearBasis_orthonormal hF (heat_shear_equation σ t)
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF
    ((heat_reference hτ t).regularity ht.le) (referenceExponent_mem 2) (hf τ hτ)
  have hi : absoluteKL m (p 0) ≠ ∞ :=
    (hv.toReferenceVersion.initial_kl ht.le hN hw₀.toProbabilityData).1.mp
      ((heatParticles_initial N ht.le τ τ).trans_ne ENNReal.zero_ne_top)
  obtain ⟨q, w, hq, _, hall⟩ := theorem1_fisher hN ht hτ e hk hd hF hi ⟨w₀, hw₀⟩
  have hh := (hall hτ hc ((heat_reference hτ t).regularity ht.le)
    (referenceExponent_mem 2) (hf τ hτ)).2 v hv.toReferenceVersion
  obtain ⟨hz, hscore⟩ := hh.2.rigidity hN ht.le hτ kernelNorm_zero hq hv.toReferenceVersion
    (heatParticles_initial N ht.le τ τ)
  refine ⟨q, w, hq, fun s hs => (hz s hs).2, hscore, ?_⟩
  intro σ hσ s hs L
  obtain ⟨⟨u, hu, _, _⟩, hest⟩ := hall hσ hc ((heat_reference hσ t).regularity ht.le)
    (referenceExponent_mem 2) (hf σ hσ)
  have h := (hest u hu).2
  have hb := h.no_interaction hτ kernelNorm_zero hs
  dsimp only at hb
  have hinit := (hu.initial_kl ht.le hN hw₀.toProbabilityData).2
  rw [heatParticles_initial N ht.le τ σ, ENNReal.toReal_zero] at hinit
  rw [← hinit, zero_add] at hb
  obtain ⟨_, htr⟩ := hq.traces
  have hn := particleEntropy_nonneg (htr.nonneg s) (htr.mass s hs) (hu.pos hs)
    (hu.density _ hs).2 (htr.reference_endpoint hu.toTraceReference hs).integrable_log_ratio
  have hg := add_nonneg hn (div_nonneg (h.defect.nonneg s hs) (Nat.cast_nonneg N))
  have hdif := mul_le_mul_of_nonneg_right (half_le_diffusionWeight σ hτ.le)
    (fisherIntegral_nonneg p w shearBasis (heatProfile σ) s)
  simpa only [Nat.cast_ofNat, L] using hdif.trans ((le_add_of_nonneg_left hg).trans hb)

end JabinWang.Checks
