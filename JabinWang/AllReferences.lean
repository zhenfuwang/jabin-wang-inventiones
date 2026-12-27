import JabinWang.TraceComparison
import JabinWang.ParticleSelection

/-!
# One particle representative for all comparisons in Theorem 1

The selection uses only the particle equation and finite initial
entropy. Each reference can be chosen independently after this step,
with its own diffusivity, regularity and positive lower bound.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure ReferenceEstimates (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (r v : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (t σ σN c : ℝ) : Prop where
  quadratic : QuadraticEstimate ρ q r v κ t σ σN c
  original : σ ≤ σN → UniformEstimate ρ q r v κ f t σ σN c ∧
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s
  entropy : intervalKL q v t = essentialKL ρ r t
  marginals : ∀ k, intervalMarginalError k q v t = essentialMarginalError k ρ r t

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v z : ℝ → Cell d → ℝ} {B : ℝ → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {P : Set ℝ}

/-- The reference used for the selection can be different from the
one used in either relative entropy comparison. -/
theorem ClosedTraces.reference_estimates (h : ClosedTraces ρ q z t B)
    (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hsol : EntropySolution ρ e F f κ σN t)
    (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ t) (hv : ReferenceVersion r v t c) :
    ReferenceEstimates ρ q r v κ f t σ σN c := by
  have hρ := hsol.choose_spec.toProbabilityData
  obtain ⟨hu, hm⟩ := h.compare_suprema hN hρ hv
  refine ⟨?_, ?_, hu, hm⟩
  · obtain ⟨w, hw⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr hp heq
    obtain ⟨q', _, hq', _, _, ha, _⟩ := hw.estimate hN hσN hsol
    exact h.compare_quadratic hN hρ hv hq' hw.toReferenceVersion ha
  · intro hle
    have ha := (theorem1_compact_of_exponent hN ht hσ hle hc e hk hd hF hr hp heq hsol).inequality
    have hb := h.compare_original hN hρ hv (κ := κ) (f := f) (σ := σ) (σN := σN) ha
    have hdens := (hr.data hp).1
    have hf := (heq.interior ht.le hdens).extend ht.le le_rfl hdens hk hd e.orthonormal hF
    obtain ⟨M, hM, hs⟩ := hdens.slab ht.le hf 0 0
    exact ⟨uniformEstimate_of_bound hv ht hN hσ hc hρ (hs.firstOrderSize_bound hM) hb, hb⟩

/-- Choose the particle flow first. Both inequalities and both
closed-interval suprema then hold for every admissible reference.
The trace used to select the particle law is taken against the
constant density, which need not solve the reference equation. -/
theorem theorem1_all_references (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ q w, ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f κ σN t ∧
      ClosedEntropySolution q w e F f κ σN t ∧
      (∃ B, ClosedTraces ρ q (fun _ _ => 1) t (fun _ => B)) ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c → ReferenceEstimates ρ q r v κ f t σ σN c := by
  obtain ⟨w, hw⟩ := hsol
  obtain ⟨q, hv, hq, b, hb⟩ := hw.selection hN ht hσN e hk hd hF h0
  refine ⟨q, w, hv, hw, hq, ⟨b, hb⟩, ?_⟩
  intro r P σ c hσ hc hr hp heq
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr hp heq
  exact ⟨⟨v, hv.toReferenceVersion, hv.regularity, hv.equation⟩,
    fun _ => hb.reference_estimates hN ht hσN hσ hc e hk hd hF ⟨w, hw⟩ hr hp heq⟩

end JabinWang
