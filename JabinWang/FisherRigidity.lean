import JabinWang.FisherZero

/-!
# Rigidity of the score for product initial data

At zero interaction norm and equal diffusivities the full relative
Fisher integral and the defect in (8) both vanish. This identifies the
score in the original particle measure, even on a nonstationary flow.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {t s σ c : ℝ}

theorem FisherEstimate.rigidity (h : FisherEstimate ρ q w e r v κ f t σ σ c)
    (hN : 0 < N) (ht : 0 ≤ t) (hσ : 0 < σ) (hk : kernelNorm κ = 0)
    (hq : EndpointSolution ρ q w e F f κ σ t) (hv : ReferenceVersion r v t c)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) = 0) :
    (∀ s ∈ Icc 0 t, q s =ᵐ[Measure.pi (fun _ => torusVolume d)] productDensity N (v s) ∧
      entropyDefect q w f κ σ s = 0 ∧ fisherIntegral ρ w e r s = 0) ∧
    ∀ i, densityScore ρ w i =ᵐ[particleLaw (Measure.pi fun _ => torusVolume d) ρ t]
      canonicalScore N e r i := by
  obtain ⟨_, htr⟩ := hq.traces
  have hp := (hq.solution.toCompactEntropySolution.congr hq.version.symm).toProbabilityData
  have hi := (hv.initial_kl ht hN hp).2
  rw [h0, ENNReal.toReal_zero] at hi
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz (s) (hs : s ∈ Icc 0 t) :
      q s =ᵐ[Measure.pi (fun _ => torusVolume d)] productDensity N (v s) ∧
        entropyDefect q w f κ σ s = 0 ∧ fisherIntegral ρ w e r s = 0 := by
    have ha := h.equal_diffusion hσ hk hs
    have hr := hv.density s hs
    have he := htr.reference_endpoint hv.toTraceReference hs
    have hu := particleEntropy_nonneg (htr.nonneg s) (htr.mass s hs) (hv.pos hs)
      hr.2 he.integrable_log_ratio
    have hd := div_nonneg (h.defect.nonneg s hs) hn.le
    have hf := mul_nonneg hσ.le (fisherIntegral_nonneg ρ w e r s)
    have hH : particleEntropy (torusVolume d) (q s) (v s) = 0 := by linarith
    have hD : entropyDefect q w f κ σ s / N = 0 := by linarith
    have hI : σ * fisherIntegral ρ w e r s = 0 := by linarith
    refine ⟨?_, (div_eq_zero_iff.mp hD).resolve_right hn.ne',
      (mul_eq_zero.mp hI).resolve_left hσ.ne'⟩
    have hpos := ae_of_all (torusVolume d) (hv.pos hs)
    have hqpos := ae_of_all (Measure.pi fun _ : Fin N => torusVolume d) (htr.nonneg s)
    have hKL := particleKL_formula hN hqpos (htr.mass s hs) hpos hr.2
    apply (particleKL_eq_zero_iff hqpos (htr.mass s hs) (hpos.mono fun _ a => a.le) hr.2).mp
    rw [← ENNReal.ofReal_toReal (hKL.1.mpr he.integrable_log_ratio), hKL.2, hH, ENNReal.ofReal_zero]
  exact ⟨hz, h.energy.eq_of_zero hN (hz t (right_mem_Icc.mpr ht)).2.2⟩

end JabinWang
