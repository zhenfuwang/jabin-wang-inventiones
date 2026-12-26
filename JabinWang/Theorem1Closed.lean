import JabinWang.Theorem1Compact
import JabinWang.ClosedDissipation

/-!
# Simultaneous entropy and relative entropy bounds at all times

Normalize the laws once. The same representative obeys Theorem 1 and
inequality (8) at each time, with the original weak gradient. No terminal
value of the external current is prescribed.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two inequalities on a common pair of representatives. -/
def ClosedEstimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ σN c : ℝ) (S : Set ℝ := Ici 1) : Prop :=
  ∃ v q, ReferenceVersion r v t c ∧ TorusReference v t c S ∧ SpaceTimeFluxEquation κ F v e σ t ∧
    ParticleVersion ρ q t ∧ ClosedEntropySolution q w e F f κ σN t ∧
    FirstOrder.extendedUpper q v κ f t σ σN c = FirstOrder.extendedUpper ρ r κ f t σ σN c ∧
    (∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s) ∧
    (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
      ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c))

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σ σN t c : ℝ} {S : Set ℝ}

/-- Retain the given gradient when upgrading the closed-interval estimate. -/
theorem Theorem1.closed (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hsol : CompactEntropySolution ρ w e F f κ σN t)
    (h : Theorem1 ρ r e F f κ t σ σN c S) :
    ClosedEstimate ρ r w e F f κ t σ σN c S := by
  obtain ⟨v, q, hv, hr, heq, hq, _, hp, hm, hu, hb, htr⟩ := h
  refine ⟨v, q, hv, hr, heq, hq, hsol.closed ht hσN e hκ hκ' hF hq hp hm ?_, hu, hb, htr⟩
  intro h0 s hs
  exact (htr ((hv.initial_kl ht.le hN hsol.toProbabilityData).1.mpr h0)).essential hs

/-- Theorem 1 and (8) on the entire closed interval from Definition 2.
The witness for the gradient is shared by the given and selected densities. -/
theorem theorem1_closed
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation κ F r e σ t)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ w, CompactEntropySolution ρ w e F f κ σN t ∧ ClosedEstimate ρ r w e F f κ t σ σN c := by
  have h := theorem1_compact hN ht hσ hσN hc e hκ hκ' hF hr heq hsol
  obtain ⟨w, hw⟩ := hsol
  exact ⟨w, hw, h.closed hN ht (hσ.trans_le hσN) e hκ hκ' hF hw⟩

theorem ClosedEstimate.theorem1 (h : ClosedEstimate ρ r w e F f κ t σ σN c S) :
    Theorem1 ρ r e F f κ t σ σN c S := by
  obtain ⟨v, q, hv, hr, heq, hq, hc, hu, hb, htr⟩ := h
  exact ⟨v, q, hv, hr, heq, hq, ⟨w, hc.toCompactEntropySolution⟩, hc.nonneg, hc.mass, hu, hb, htr⟩

/-- At a prescribed trace the original density satisfies (8) as well,
even if it was only a probability law almost everywhere in time. -/
theorem ClosedEstimate.dissipation (h : ClosedEstimate ρ r w e F f κ t σ σN c S)
    (hN : 0 < N) {s : ℝ} (hs : s ∈ Icc 0 t)
    (hρ : JointConvergence ρ (ρ s) (traceFilter t s)) : ExtendedDissipation ρ w f κ σN s := by
  obtain ⟨v, q, hv, _, _, hq, hc, _, _, htr⟩ := h
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) = ∞
  · exact extendedDissipation_of_infinite h0
  have hprob := hc.toProbabilityData.congr hq.symm
  have ht := htr ((hv.initial_kl (hs.1.trans hs.2) hN hprob).1.mpr h0)
  exact (hq.extendedDissipation hs.2 (ht.eq_of_jointConvergence hs hρ).symm).mpr
    (hc.inequality s hs)

end JabinWang
