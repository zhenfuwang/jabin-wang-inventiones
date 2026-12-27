import JabinWang.DissipativeBalance

/-!
# Subtraction of (8) and the material log identity on the closed interval

The unnormalized relative entropy plus the original nonnegative defect
is absolutely continuous. The rate uses the same weak gradient for
every reference. The statement includes both endpoints.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {S : Set ℝ}

theorem EndpointSolution.absolute_balance (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ σN t) :
    DissipativeBalance (fun s => logPairing (Measure.pi fun _ => torusVolume d) (q s) (q s))
      (entropyDefect q w f κ σN)
      (particlePairing q (absoluteRate (densityScore q w) e f (kernelVector hk hd) σN)) t := by
  obtain ⟨_, hb, hd⟩ := h.production hN ht hσN e hk hd hF h0
  refine ⟨hd, hb.integrable, fun s hs => ?_⟩
  simpa only [entropyDefect, add_sub_cancel] using hb.increment s hs

theorem EndpointSolution.relative_balance (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ σN t)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : CompactFluxEquation κ F r e σ t) :
    let W := kernelMatrix hk hd
    let U := kernelVector hk hd
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    ∃ M v Q, SobolevReference r v P Q R t c M ∧ ReferenceVersion r v t c ∧
      let u := densityScore q w
      let b := particlePairing q (absoluteRate u e f U σN)
      let g := particlePairing q (materialLogRate v u e Q R σN)
      ∀ z, ReferenceVersion r z t c →
        DissipativeBalance (fun s => N * particleEntropy (torusVolume d) (q s) (z s))
          (entropyDefect q w f κ σN) (fun s => b s - g s) t := by
  intro W U P a R
  obtain ⟨M, v, Q, hv, hv', _, hb⟩ := h.log_balance ht hσN hc e hk hd hF h0 hr hp heq
  obtain ⟨_, htr⟩ := h.traces
  have ha := h.absolute_balance hN ht hσN e hk hd hF h0
  refine ⟨M, v, Q, hv, hv', fun z hz => ha.subtract (hb z hz) ?_⟩
  intro s hs
  unfold particleEntropy
  rw [normalizedRelativeEntropy_split (htr.reference_endpoint hz.toTraceReference hs),
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
  rfl

end JabinWang
