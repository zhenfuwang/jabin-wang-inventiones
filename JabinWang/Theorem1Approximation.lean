import JabinWang.ApproximationEstimate

/-!
# Theorem 1 with arbitrary smooth kernel approximations

A bounded sequence in the two negative norms converging on periodic
tests suffices. The equations and inequality in the hypotheses use
only limits of ordinary integrals. The quantitative estimate depends
on the limiting kernel, independently of the approximation bound.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {κ : KernelDistribution d} {L : ℕ → Fin d → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {σ σN t c : ℝ} {S : Set ℝ}

/-- A single spatial exponent suffices for all admissible approximations. -/
theorem theorem1_approximation_of_exponent
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (ha : SmoothKernelApproximation L κ)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c S)
    (hp : referenceExponent d ∈ S)
    (heq : FluxEquationByApproximation L F r e σ t)
    (hsol : EntropySolutionByApproximation ρ w e F f L σN t) :
    ApproximationEstimate ρ r w e F f κ L t σ σN c S := by
  obtain ⟨hk, hd⟩ := ha.convergence.limit
  have hr0 := (hr.data hp).1
  have hm := (ha.flux_iff ht.le hr0 e.orthonormal hF).mp heq
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · have hσ' := hσ.trans_le hσN
    have hw := (entropySolutionByApproximation_iff ha ht hσ' e hF h0).mp hsol
    have hu := theorem1_compact_of_exponent hN ht hσ hσN hc e hk hd hF hr hp hm ⟨w, hw⟩
    obtain ⟨v, q, hv, hr', he, hq, hclosed, hupper, hb, htr⟩ :=
      hu.closed hN ht hσ' e hk hd hF hw
    have hq0 : absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) ≠ ∞ := by
      unfold absoluteKL
      rw [← densityKL_congr hq.initial (ae_eq_refl _)]
      exact h0
    exact ⟨v, q, hv, hr', fun _ h =>
      (h.flux_iff ht.le (hr'.data hp).1 e.orthonormal hF).mpr he.compact, hq,
      hsol.congr hq, hclosed.nonneg, hclosed.mass, hupper, hb, fun hfin =>
      ⟨htr hfin, hclosed, fun _ h => hclosed.approximation h ht e.orthonormal hq0⟩⟩
  · have hi := hm.interior ht.le hr0
    have hf := hi.extend ht.le le_rfl hr0 hk hd e.orthonormal hF
    obtain ⟨_, v, _, _, hrv, _⟩ := hf.representative ht hr0 (kernelSplit_chosen hk hd)
      e.orthonormal hF
    have hv : ReferenceVersion r v t c := ⟨hrv.traceReference hc, hrv.initial, hrv.agree⟩
    have hr' := hv.torus ht.le hr
    have he := (hv.equation ht.le hi).spaceTime ht le_rfl hr' hp hk hd e.orthonormal hF
    have hu := mt (hv.initial_kl ht.le hN hsol.toProbabilityData).1.mp h0
    obtain ⟨q, hq, hpos, hmass⟩ := hsol.toProbabilityData.version
    refine ⟨v, q, hv, hr', fun _ h =>
      (h.flux_iff ht.le (hr'.data hp).1 e.orthonormal hF).mpr he.compact, hq,
      hsol.congr hq, hpos, fun s _ => hmass s, FirstOrder.extendedUpper_congr hv hq,
      ?_, fun hfin => (hu hfin).elim⟩
    intro s _
    rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp hu)]
    exact le_top

/-- Theorem 1 when (2), (6), and (8) are evaluated by the same sequence
of smooth kernels. The sequence produced by the two hypotheses on the
kernel in the paper is given by `regularizedKernel_approximation`. -/
theorem theorem1_approximation
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (ha : SmoothKernelApproximation L κ)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : FluxEquationByApproximation L F r e σ t)
    (hsol : EntropySolutionByApproximation ρ w e F f L σN t) :
    ApproximationEstimate ρ r w e F f κ L t σ σN c :=
  theorem1_approximation_of_exponent hN ht hσ hσN hc e ha hF hr (referenceExponent_mem d)
    heq hsol

end JabinWang
