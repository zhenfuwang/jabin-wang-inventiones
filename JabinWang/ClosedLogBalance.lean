import JabinWang.MaterialLogIdentity
import JabinWang.ObservedBalance

/-!
# Absolute continuity of the logarithmic pairing through the last time

The identity uses only the compactly supported particle equation.
Although the ordinary advection integral may require a separate
endpoint condition, the material rate needs none.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second term in the split of N times the relative entropy. -/
noncomputable def referencePairing (q : ℝ → (Fin N → Cell d) → ℝ)
    (v : ℝ → Cell d → ℝ) (s : ℝ) : ℝ :=
  logPairing (Measure.pi fun _ => torusVolume d) (q s) (productDensity N (v s))

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {S : Set ℝ}

theorem EndpointSolution.log_balance (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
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
      let g := materialLogRate v (densityScore q w) e Q R σN
      Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) q t) ∧
      ∀ z, ReferenceVersion r z t c → IntegralBalance (referencePairing q z) (particlePairing q g) t := by
  intro W U P a R
  have hi := h.solution.interior ht hσN e hk hd hF.measurable
    (h.version.initial_absolute.symm.trans_ne h0)
  obtain ⟨M, v, Q, hv, hg, he⟩ := hi.log_identity ht hσN hc e hk hd hF hr hp
    (heq.interior ht.le (hr.data hp).1)
  have hv' : ReferenceVersion r v t c := ⟨hv.traceReference hc, hv.initial, hv.agree⟩
  obtain ⟨_, htr⟩ := h.traces
  refine ⟨M, v, Q, hv, hv', hg, fun z hz => ?_⟩
  have heqv := hz.unique hv' ht
  have hb : IntegralBalance (referencePairing q v)
      (particlePairing q (materialLogRate v (densityScore q w) e Q R σN)) t :=
    htr.observed_balance ht.le hv'.log_product_continuous (fun _ => hv'.log_product_bounded) hg he
  refine ⟨hb.integrable, fun s hs => ?_⟩
  unfold referencePairing
  rw [heqv hs, heqv (left_mem_Icc.mpr ht.le)]
  exact hb.increment s hs

/-- No terminal integrability assumption on the external speed. -/
theorem EndpointSolution.log_ac (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ σN t)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : CompactFluxEquation κ F r e σ t) (hv : ReferenceVersion r v t c) :
    AbsolutelyContinuousOnInterval (referencePairing q v) 0 t := by
  obtain ⟨_, _, _, _, _, _, hrate⟩ := h.log_balance ht hσN hc e hk hd hF h0 hr hp heq
  exact (hrate v hv).ac ht.le

end JabinWang
