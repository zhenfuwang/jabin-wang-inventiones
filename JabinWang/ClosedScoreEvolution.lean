import JabinWang.WeakScoreIdentity
import JabinWang.ClosedRelativeBalance

/-!
# Equation (29) through T with the exact difference in (8)

The weak comparison is initially local in time. The integral of the
reduced interaction is continuous up to T. The other terms in the
identity are continuous by the integral balances and the Fisher bound.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {S : Set ℝ}

theorem DissipativeBalance.normalized {H D g : ℝ → ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (h : DissipativeBalance (fun s => N * H s) D g t) :
    ContinuousOn (fun s => H s + D s / N) (Icc 0 t) := by
  have hc := (h.balance.ac ht).continuousOn
  rw [uIcc_of_le ht] at hc
  simpa only [add_div, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'] using
    hc.div_const (N : ℝ)

theorem EndpointSolution.score_evolution (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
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
    let u := densityScore q w
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    ∃ M v Q, SobolevReference r v P Q R t c M ∧ ReferenceVersion r v t c ∧
      MaterialComparison q v u e Q R (empiricalDivergence q u e P)
        σ σN t c (4 * kernelNorm κ) (FirstOrder.size r t) ∧
      ScoreEvolution m q u (referenceScore e v Q) (reducedInteraction (torusVolume d) q v u e Q)
        (fun s => particleEntropy (torusVolume d) (q s) (v s))
        (entropyDefect q w f κ σN) σ σN t := by
  intro W U P a R u m
  have hinit := h.version.initial_absolute.symm.trans_ne h0
  have hs := h.solution.interior ht hσN e hk hd hF.measurable hinit
  obtain ⟨M, v, Q, hv, hdata⟩ := hs.material_fields ht hσN hc e hk hd hF hr hp
    (heq.interior ht.le (hr.data hp).1)
  have hz : ReferenceVersion r v t c := ⟨hv.traceReference hc, hv.initial, hv.agree⟩
  have hf := (h.solution.finiteAt hinit t (right_mem_Icc.mpr ht.le)).fisher
  haveI : IsFiniteMeasure (particleLaw m q t) := particleLaw_finite hs.measurable hs.nonneg hs.mass
  have hu := (hs.testing.coordinates e.orthonormal (right_mem_Icc.mpr ht.le) hf).1
  have hb := hv.slab.score_mem (ρ := q) e.orthonormal hc
    (fun s hst => (hv.density s hst).1) hdata.bounds
  obtain ⟨_, htr⟩ := h.traces
  obtain ⟨_, _, _, _, _, hl⟩ := h.relative_balance hN ht hσN hc e hk hd hF h0 hr hp heq
  have hcont := (hl v hz).normalized hN ht.le
  refine ⟨M, v, Q, hv, hz, hdata, ScoreEvolution.of_ae ht hs.measurable hs.nonneg hu hb
    hdata.interaction hcont ?_⟩
  exact MaterialComparison.ae_identity (U := U) (W := W) hdata hN e.orthonormal
    (kernelSplit_chosen hk hd) (mul_nonneg (by norm_num) (kernelNorm_nonneg κ))
    hF rfl hs.testing hf hz.toTraceReference
    (htr.reference_endpoint hz.toTraceReference (left_mem_Icc.mpr ht.le))

end JabinWang
