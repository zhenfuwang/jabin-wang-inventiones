import JabinWang.CenterParticle
import JabinWang.FluxPaths

/-!
# From the empirical equation to the centered entropy formulation

The reference solution enters only after the empirical equations and
entropy inequality have been specified. The conversion works for every
fixed decomposition satisfying the two distributional kernel identities.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {σN t : ℝ}
  {κ : KernelDistribution d} {r : ℝ → Cell d → ℝ} {K c σ : ℝ}

/-- Construct the centered weak equations using only the reference
flux equation and the particle data. No quantitative Hessian slope is
required for this conversion. -/
theorem UncenteredEntropySolution.centered
    (h : UncenteredEntropySolution ρ w e F f W U σN t)
    (ht : 0 < t) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (heq : TorusFluxEquation κ F r e σ t) :
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    DistributionalEntropySolution ρ r w e P R σN t := by
  intro P a R
  obtain ⟨M, v, Q, hs, hv, _, hi⟩ := heq.representative ht hr hk he hF
  have hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2) :=
    canonicalGrad_measurable hr.measurable
  have hfield := hF.distributional.externalField
  have hW (s) : (P s).V = translatedMatrix W := rfl
  have hU (s) : (P s).U = fun j x y => U j (x - y) := rfl
  have hR (q x) : R.drift q x = F x + meanVelocity W U r P e q x := rfl
  refine ⟨⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.fisherGradient he,
    ?_, ?_, ?_⟩, ?_⟩
  · have hj := h.configuration_eq he hn hfield hk hc hs hg hW hU hR
    exact h.joint.congr_drift ht.le fun φ hφ => hj.mono fun _ hq => hq φ hφ
  · intro φ hφ
    have hm := h.moving_eq he hn hfield hk hc hs hg hW hU hR ht hv hi
    apply (h.moving φ hφ).congr_primitive
    filter_upwards [hm] with s hq
    dsimp only
    rw [hq φ hφ]
  · filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc] with s hd hst
    dsimp only [R, singularReference]
    rw [hfield.divergence_pairing ρ hst]
    exact hd
  · obtain ⟨B, hB, hb⟩ := hr.slab ht.le heq W U
    exact h.current.add_mean h.measurable h.nonneg h.mass hk he hfield hb hB hg

end JabinWang
