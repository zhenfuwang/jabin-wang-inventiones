import JabinWang.ExtendedDefinition2
import JabinWang.KLUpper
import JabinWang.Definition2Traces

/-!
# Theorem 1 from inequality (8) with extended integrals

The proof separates the two possible initial entropies. When the
initial entropy is finite, (8) supplies all the integrability data,
and the estimate holds on the selected traces. When it is infinite,
the reference equation still yields a bounded logarithm at time zero.
The initial KL divergence is then infinite, so the estimate holds for
any choice at exceptional times.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {F : Cell d → E}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN t c : ℝ} {S : Set ℝ}

theorem FirstOrder.extendedUpper_congr (hv : ReferenceVersion r v t c)
    (hq : ParticleVersion ρ q t) :
    extendedUpper q v κ f t σ σN c = extendedUpper ρ r κ f t σ σN c := by
  have he : normalizedEntropy N (Measure.pi fun _ => torusVolume d) (q 0) =
      normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0) := by
    refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
    filter_upwards [hq.initial] with x hx
    simp only [hx]
  have ha : v 0 =ᵐ[torusVolume d] r 0 := ae_restrict_of_ae hv.initial
  funext s
  unfold extendedUpper coefficient
  rw [he, hv.size, particleKL_congr hq.initial.symm ha]

/-- Representatives which are solutions of the same equations, with
the estimate at every time. With finite initial entropy the selected
joint law has all the trace properties of the real-valued theorem. -/
def FirstOrder.ExtendedConclusion (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ σN c : ℝ) (S : Set ℝ := Ici 1) : Prop :=
  ∃ v q, ReferenceVersion r v t c ∧ TorusReference v t c S ∧ SpaceTimeFluxEquation κ F v e σ t ∧
    ParticleVersion ρ q t ∧ ExtendedEntropySolution q w e F f κ σN t ∧
    (∀ s x, 0 ≤ q s x) ∧ (∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
    FirstOrder.extendedUpper q v κ f t σ σN c = FirstOrder.extendedUpper ρ r κ f t σ σN c ∧
    (∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s) ∧
    (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
      ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c))

/-- Theorem 1 using just the exponent 2(d+1). No finiteness of the
entropy or Fisher integral is a hypothesis. -/
theorem theorem1_extended_of_exponent
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : ExtendedEntropySolution ρ w e F f κ σN t) :
    FirstOrder.ExtendedConclusion ρ r w e F f κ t σ σN c S := by
  have hσ' := hσ.trans_le hσN
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · have h := theorem1_definition2_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr hp heq
      (hsol.finite hσ' h0)
    obtain ⟨v, q, hv, hr', heq', _, _, hq, _⟩ := h.traces
    have hvq := hq.version hsol.measurable
    refine ⟨v, q, hv, hr', heq', hvq, hsol.congr ht.le hσ' hvq, hq.nonneg, hq.mass,
      FirstOrder.extendedUpper_congr hv hvq, ?_, fun _ => hq⟩
    intro s hs
    rw [FirstOrder.extendedUpper_eq hN ht.le hσ hs.1 hv hsol.toProbabilityData h0]
    exact (hq.estimate s hs).kl hN hv.toTraceReference hs (ae_of_all _ (hq.nonneg s)) (hq.mass s hs)
  · have hd := (hr.data hp).1
    have hf := heq.extend ht.le le_rfl hd hκ hκ' e.orthonormal hF
    obtain ⟨M, v, Q, _, hr0, _⟩ := hf.representative ht hd (kernelSplit_chosen hκ hκ')
      e.orthonormal hF
    have hv : ReferenceVersion r v t c := ⟨hr0.traceReference hc, hr0.initial, hr0.agree⟩
    have hr' := hv.torus ht.le hr
    have heq' := (hv.equation ht.le heq).spaceTime ht le_rfl hr' hp hκ hκ' e.orthonormal hF
    have hu := mt (hv.initial_kl ht.le hN hsol.toProbabilityData).1.mp h0
    obtain ⟨q, hvq, hq, hm⟩ := hsol.toProbabilityData.version
    refine ⟨v, q, hv, hr', heq', hvq, hsol.congr ht.le hσ' hvq, hq, fun s _ => hm s,
      FirstOrder.extendedUpper_congr hv hvq, ?_, fun hfin => (hu hfin).elim⟩
    intro s _
    rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp hu)]
    exact le_top

/-- Theorem 1 for the hypotheses in the paper, written with KL
divergence and (8) in extended arithmetic. -/
theorem theorem1_extended
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : ExtendedEntropySolution ρ w e F f κ σN t) :
    FirstOrder.ExtendedConclusion ρ r w e F f κ t σ σN c :=
  theorem1_extended_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr (referenceExponent_mem d)
    heq hsol

/-- The extended inequality on the original input laws. -/
theorem FirstOrder.ExtendedConclusion.inequality
    (h : ExtendedConclusion ρ r w e F f κ t σ σN c S) :
    let M := coefficient ρ r f t σ σN c
    let k := kernelNorm κ
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) ≤
      ENNReal.ofReal (Real.exp (M * (k + k ^ 2) * s)) *
        (H₀ + 1 / N + ENNReal.ofReal (M * (1 + s * (1 + k ^ 2)) * |σ - σN|)) := by
  obtain ⟨v, q, hv, _, _, hq, _, _, _, _, hb, _⟩ := h
  filter_upwards [hv.agree, hq.agree, ae_restrict_mem measurableSet_Icc] with s he he' hs
  have ha : r s =ᵐ[torusVolume d] v s := ae_restrict_of_ae he.symm
  rw [particleKL_congr he' ha]
  exact hb s hs

/-- Any prescribed essential trace has the estimate. The probability
condition on the prescribed trace follows by testing against constants
when the initial relative entropy is finite. -/
theorem FirstOrder.ExtendedConclusion.at_trace
    (h : ExtendedConclusion ρ r w e F f κ t σ σN c S)
    (ht : 0 < t) (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 t) {p : (Fin N → Cell d) → ℝ}
    (hlim : JointConvergence ρ p (traceFilter t s)) :
    particleKL (torusVolume d) p (r s) ≤ extendedUpper ρ r κ f t σ σN c s := by
  by_cases h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞
  · obtain ⟨v, q, hv, _, _, _, _, _, _, _, hb, hq⟩ := h
    rw [← hv.eq_of_continuous ht hr hv.agree hs,
      ← particleKL_congr ((hq h0).eq_of_jointConvergence hs hlim) (ae_eq_refl (v s))]
    exact hb s hs
  · rw [extendedUpper_infinite (not_ne_iff.mp h0)]
    exact le_top

/-- Closed-interval estimate on the supplied densities, assuming only
continuity against smooth joint tests on the particle side. -/
theorem theorem1_extended_continuous
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : ExtendedEntropySolution ρ w e F f κ σN t)
    (hrc : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρc : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s := by
  have h := theorem1_extended hN ht hσ hσN hc e hκ hκ' hF hr heq hsol
  intro s hs
  exact h.at_trace ht hrc hs (fun φ hφ => (hρc φ hφ s hs).tendsto.mono_left (traceFilter_le _ _))

/-- The degenerate interval needs no trace selection or PDE hypotheses. -/
theorem theorem1_extended_zero :
    ∀ s ∈ Icc (0 : ℝ) 0, particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f 0 σ σN c s := by
  intro s hs
  rw [le_antisymm hs.2 hs.1, FirstOrder.extendedUpper]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact (le_self_add.trans le_self_add)

end JabinWang
