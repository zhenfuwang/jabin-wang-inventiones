import JabinWang.UniformEstimate

/-!
# Theorem 1 simultaneously for all particle counts

First select one continuous version of the reference solution. For
each particle system choose a joint density satisfying (8) and the
relative entropy estimate throughout the closed interval. All bounds
on the inputs can be chosen after the laws have been selected.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reference is selected before quantifying over particle systems. -/
structure UniformTheorem1 (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ c : ℝ) (S : Set ℝ := Ici 1) : Prop extends ReferenceVersion r v t c where
  regularity : TorusReference v t c S
  equation : SpaceTimeFluxEquation κ F v e σ t
  estimate : ∀ {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {σN : ℝ},
    0 < N → σ ≤ σN → EntropySolution ρ e F f κ σN t →
    ∃ q w, ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f κ σN t ∧
      ClosedEntropySolution q w e F f κ σN t ∧ UniformEstimate ρ q r v κ f t σ σN c ∧
      ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
        FirstOrder.extendedUpper ρ r κ f t σ σN c s

variable {r v : ℝ → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {κ : KernelDistribution d} {t σ c : ℝ} {S : Set ℝ}

theorem theorem1_uniform_of_exponent
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c S)
    (hp : referenceExponent d ∈ S) (heq : CompactFluxEquation κ F r e σ t) :
    ∃ v, UniformTheorem1 r v e F f κ t σ c S := by
  have h := (hr.data hp).1
  have hi := heq.interior ht.le h
  have hf := hi.extend ht.le le_rfl h hk hd e.orthonormal hF
  obtain ⟨M, hM, hs⟩ := h.slab ht.le hf 0 0
  obtain ⟨_, v, _, _, hrv, _⟩ := hf.representative ht h (kernelSplit_chosen hk hd)
    e.orthonormal hF
  have hv : ReferenceVersion r v t c := ⟨hrv.traceReference hc, hrv.initial, hrv.agree⟩
  have hr' := hv.torus ht.le hr
  refine ⟨v, hv, hr', (hv.equation ht.le hi).spaceTime ht le_rfl hr' hp hk hd
    e.orthonormal hF, ?_⟩
  intro N ρ σN hN hσN hsol
  have hu := theorem1_compact_of_exponent hN ht hσ hσN hc e hk hd hF hr hp heq hsol
  obtain ⟨w, hw⟩ := hsol
  obtain ⟨u, q, hu', _, _, hq, hclosed, _, hb, _⟩ :=
    hu.closed hN ht (hσ.trans_le hσN) e hk hd hF hw
  have hb' (s) (hst : s ∈ Icc 0 t) : particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s := by
    rw [hv.unique hu' ht hst]
    exact hb s hst
  exact ⟨q, w, hq, hw, hclosed, uniformEstimate_of_bound hv ht hN hσ hc hw.toProbabilityData
    (hs.firstOrderSize_bound hM) hb', hb'⟩

theorem theorem1_uniform
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation κ F r e σ t) :
    ∃ v, UniformTheorem1 r v e F f κ t σ c :=
  theorem1_uniform_of_exponent ht hσ hc e hk hd hF hr (referenceExponent_mem d) heq

end JabinWang
