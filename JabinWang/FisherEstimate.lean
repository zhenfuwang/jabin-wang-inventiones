import JabinWang.ClosedScoreEvolution
import JabinWang.FisherGronwall
import JabinWang.FisherVersion

/-!
# A simultaneous entropy and relative Fisher estimate

Use the same fitted fields for the weak identity and the spatial
reduction. The final Fisher term is written with the original
densities, independently of all choices of continuous representatives.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure FisherEstimate (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r v : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (t σ σN c : ℝ) : Prop where
  energy : RelativeFisherData ρ w e r t
  defect : EntropyDefect (entropyDefect q w f κ σN) t
  bound : ∀ θ, 0 < θ → θ ≤ σN → ∀ s ∈ Icc 0 t,
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ σN s / N +
      (diffusionWeight σ σN - θ / 2) * fisherIntegral ρ w e r s ≤
        FirstOrder.quadraticUpper ρ r κ t θ σ σN c s

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v z : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c θ : ℝ} {S : Set ℝ}

/-- Estimate the integrated relative Fisher information on every prefix.
The exponent uses the same first-order size as the quadratic entropy bound. -/
theorem EndpointSolution.fisher_estimate (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ σN t)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : CompactFluxEquation κ F r e σ t) (hz : ReferenceVersion r z t c) :
    FisherEstimate ρ q w e r z κ f t σ σN c := by
  obtain ⟨M, v, Q, hv, hv', hmat, he⟩ := h.score_evolution hN ht hσN hc e hk hd hF h0 hr hp heq
  obtain ⟨B, hq⟩ := h.traces
  have hdef := (h.absolute_balance hN ht hσN e hk hd hF h0).defect
  have hu := he.particle
  have hb := he.reference
  have hcan (i : Fin N) := (hb i).ae_eq
    (hv.canonical_score hr.measurable q (right_mem_Icc.mpr ht.le) e i)
  have hvq := ParticleVersion.relative_fisher (e := (e : Fin d → E)) (r := r) (w := w)
    h.version ht.le hq.nonneg hu hcan
  refine FisherEstimate.mk hvq hdef ?_
  intro θ hθ hle s hs
  have hβ := (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2)).trans
    (half_le_diffusionWeight σ hσN.le)
  have hscore := ae_integrable_spatial_score
    (ν := Measure.pi fun _ : Fin N => torusVolume d)
    (u := fun (i : Fin N) z => densityScore q w i z - referenceScore e v Q i z)
    hq.measurable hq.nonneg (fun i => (hu i).sub (hb i))
  have hbound := he.estimate hN hσN hβ
    (FirstOrder.quadraticGrowth_nonneg κ hθ c (FirstOrder.size r t))
    hq.measurable hq.nonneg hq.mass
    (fun i a ha => referenceScore_bound e.orthonormal (hmat.bounds a ha) hc
      (hv.density a ha).1 i) hdef.nonneg hdef.initial (by
      filter_upwards [hmat.reduction hN _ (half_pos hθ), hscore, ae_restrict_mem measurableSet_Icc]
        with a ha hi hat
      exact ha _ le_rfl (hq.reference_endpoint hv'.toTraceReference hat) hi) s hs
  rw [hz.unique hv' ht hs, h.version.fisher_integral hs.2, hv.fisher_eq hr.measurable q w e hs,
    h.version.quadraticUpper]
  unfold FirstOrder.quadraticUpper
  rw [← particleEntropy_congr_reference (q 0) hv.initial]
  exact hbound

end JabinWang
