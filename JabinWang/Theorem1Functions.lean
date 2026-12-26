import JabinWang.FunctionEstimate

/-!
# Theorem 1 for ordinary weak equations

The hypotheses on the two solutions are written entirely in terms of
Lebesgue integrals. In particular, no convergence of regularized
kernels is an input. As in the distributional formulation, only one
finite spatial exponent is needed.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {σ σN t c : ℝ} {S : Set ℝ}

/-- Ordinary integrals in (2), (6) and (8), with one finite exponent. -/
theorem theorem1_functions_of_exponent
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (hK : IntegrableKernel K D)
    (hk : NegSobolev (functionKernel K)) (hd : NegSobolev (kernelDiv (functionKernel K)))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c S)
    (hp : referenceExponent d ∈ S)
    (heq : FunctionFluxEquation K F r e σ t)
    (hsol : FunctionEntropySolution ρ w e F f K D σN t) :
    FunctionEstimate ρ r w e F f K D t σ σN c S := by
  have hr0 := (hr.data hp).1
  have hm := (functionFlux_iff_compact hK.density ht.le hr0).mp heq
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · have hσ' := hσ.trans_le hσN
    have ha := hsol.compact ht hσ' e.orthonormal hk hd hK.density hK.divergence h0
    have h := theorem1_compact_of_exponent hN ht hσ hσN hc e hk hd hF hr hp hm ⟨w, ha⟩
    exact (h.closed hN ht hσ' e hk hd hF ha).functions ht.le e.orthonormal hp hK hd hsol
  · have hi := hm.interior ht.le hr0
    have hf := hi.extend ht.le le_rfl hr0 hk hd e.orthonormal hF
    obtain ⟨M, v, Q, _, hrv, _⟩ := hf.representative ht hr0 (kernelSplit_chosen hk hd)
      e.orthonormal hF
    have hv : ReferenceVersion r v t c := ⟨hrv.traceReference hc, hrv.initial, hrv.agree⟩
    have hr' := hv.torus ht.le hr
    have hv' := (hv.equation ht.le hi).spaceTime ht le_rfl hr' hp hk hd e.orthonormal hF
    have hfv := (functionFlux_iff_compact hK.density ht.le (hr'.data hp).1).mpr hv'.compact
    have hu := mt (hv.initial_kl ht.le hN hsol.toProbabilityData).1.mp h0
    obtain ⟨q, hq, hpos, hmass⟩ := hsol.toProbabilityData.version
    refine ⟨v, q, hv, hr', hfv, hq, hsol.congr hq, hpos, fun s _ => hmass s,
      ?_, FirstOrder.extendedUpper_congr hv hq, ?_, fun hfin => (hu hfin).elim⟩
    · intro s _ _
      have hq0 : absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) = ∞ := by
        unfold absoluteKL
        rw [← densityKL_congr hq.initial (ae_eq_refl _)]
        exact not_ne_iff.mp h0
      simp [FunctionDissipation, hq0]
    · intro s _
      rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp hu)]
      exact le_top

/-- Theorem 1 from Definition 2 with ordinary integrals and the spatial
regularity assumed in the paper. Neither K nor div K needs to be bounded. -/
theorem theorem1_functions
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (hK : IntegrableKernel K D)
    (hk : NegSobolev (functionKernel K)) (hd : NegSobolev (kernelDiv (functionKernel K)))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : FunctionFluxEquation K F r e σ t)
    (hsol : FunctionEntropySolution ρ w e F f K D σN t) :
    FunctionEstimate ρ r w e F f K D t σ σN c :=
  theorem1_functions_of_exponent hN ht hσ hσN hc e hK hk hd hF hr (referenceExponent_mem d)
    heq hsol

end JabinWang
