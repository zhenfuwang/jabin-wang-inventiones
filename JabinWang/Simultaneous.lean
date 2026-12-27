import JabinWang.TraceSupremum
import JabinWang.TraceMarginal
import JabinWang.Theorem1Quadratic

/-!
# One selection for both forms of Theorem 1

The relative entropy envelope for the quadratic estimate yields a
closed trace. Transfer the original estimate to that same trace.
Both solutions use the same weak gradient witness.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All the bounds hold for one version of the joint density. The
original estimate is asserted in the diffusivity range of the paper. -/
structure SelectedLaw (ρ q : ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ σN c : ℝ) : Prop extends ParticleVersion ρ q t where
  equation : ∃ w, CompactEntropySolution ρ w e F f κ σN t ∧ ClosedEntropySolution q w e F f κ σN t
  quadratic : QuadraticEstimate ρ q r v κ t σ σN c
  original : σ ≤ σN → UniformEstimate ρ q r v κ f t σ σN c ∧
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s
  traces : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
    ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t σN σ σN c)

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {t σ σN c : ℝ} {P : Set ℝ}

theorem SelectedLaw.suprema (h : SelectedLaw ρ q r v e F f κ t σ σN c)
    (ht : 0 < t) (hn : 0 < N) (hv : ReferenceVersion r v t c)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) :
    intervalKL q v t = essentialKL ρ r t ∧
    ∀ k, intervalMarginalError k q v t = essentialMarginalError k ρ r t := by
  obtain ⟨_, hw, _⟩ := h.equation
  exact ⟨(h.traces h0).intervalKL_eq ht hn hv h.toParticleVersion,
    (h.traces h0).intervalMarginalError_eq hw.toProbabilityData hv⟩

/-- Select one reference for all particle counts and all strictly positive
particle diffusivities. For finite initial KL the choice attains the
essential suprema of both errors as actual closed-interval suprema. -/
theorem theorem1_simultaneous (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ t) :
    ∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t ∧
      ∀ {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {σN : ℝ}, 0 < N → 0 < σN →
        EntropySolution ρ e F f κ σN t → ∃ q, SelectedLaw ρ q r v e F f κ t σ σN c := by
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr hp heq
  refine ⟨v, hv.toReferenceVersion, hv.regularity, hv.equation, ?_⟩
  intro N ρ σN hN hσN hsol
  obtain ⟨q, w, hq, hw, hclosed, hu, htr⟩ := hv.estimate hN hσN hsol
  refine ⟨q, hq, ⟨w, hw, hclosed⟩, hu, ?_, htr⟩
  intro hle
  have hdens := (hr.data hp).1
  have hf := (heq.interior ht.le hdens).extend ht.le le_rfl hdens hk hd e.orthonormal hF
  obtain ⟨M, hM, hs⟩ := hdens.slab ht.le hf 0 0
  refine (fun hb => ⟨uniformEstimate_of_bound hv.toReferenceVersion ht hN hσ hc
    hw.toProbabilityData (hs.firstOrderSize_bound hM) hb, hb⟩) ?_
  by_cases h0 : particleKL (torusVolume d) (ρ 0) (r 0) = ∞
  · intro s _
    rw [FirstOrder.extendedUpper_infinite h0]
    exact le_top
  have hi := (hv.initial_kl ht.le hN hw.toProbabilityData).1.mp h0
  have hform := fun s (hs : s ∈ Icc 0 t) =>
    FirstOrder.extendedUpper_eq (κ := κ) (f := f) (σN := σN)
      hN ht.le hσ hs.1 hv.toReferenceVersion hw.toProbabilityData hi
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s :=
    (theorem1_compact_of_exponent hN ht hσ hle hc e hk hd hF hr hp heq hsol).inequality
  have hb := (htr h0).transfer ht hN hv.toReferenceVersion
    (G := FirstOrder.upper ρ r κ f t σ σN c) FirstOrder.upper_continuous.continuousOn
    ((ha.and (ae_restrict_mem measurableSet_Icc)).mono fun u hu => hu.1.trans_eq (hform u hu.2))
  exact fun s hs => (hb s hs).trans_eq (hform s hs).symm

end JabinWang
