import JabinWang.CompactFlux
import JabinWang.CompactLimits
import JabinWang.Theorem1Extended

/-!
# Theorem 1 from the two space-time equations and Definition 2

Each equation acts on a single smooth periodic test supported before
the final time. The assumptions use neither a potential decomposition
nor time-slice identities. The particle density is an entropy solution
in the sense of (6) and (8), allowing infinite initial entropy.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The estimate at every time for representatives solving the same
equations, with the original right hand side. The finite case also
identifies the representatives by their traces. -/
def Theorem1 (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ σN c : ℝ) (S : Set ℝ := Ici 1) : Prop :=
  ∃ v q, ReferenceVersion r v t c ∧ TorusReference v t c S ∧ SpaceTimeFluxEquation κ F v e σ t ∧
    ParticleVersion ρ q t ∧ EntropySolution q e F f κ σN t ∧
    (∀ s x, 0 ≤ q s x) ∧ (∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
    FirstOrder.extendedUpper q v κ f t σ σN c = FirstOrder.extendedUpper ρ r κ f t σ σN c ∧
    (∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s) ∧
    (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
      ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c))

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σ σN t c : ℝ} {S : Set ℝ}

theorem EntropySolution.congr {q : ℝ → (Fin N → Cell d) → ℝ}
    (h : EntropySolution ρ e F f κ σN t) (hv : ParticleVersion ρ q t) :
    EntropySolution q e F f κ σN t := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.congr hv⟩

/-- A single finite exponent suffices. -/
theorem theorem1_compact_of_exponent
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : CompactFluxEquation κ F r e σ t)
    (hsol : EntropySolution ρ e F f κ σN t) :
    Theorem1 ρ r e F f κ t σ σN c S := by
  obtain ⟨w, hw⟩ := hsol
  have hd := (hr.data hp).1
  have heq' := heq.interior ht.le hd
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · have hσ' := hσ.trans_le hσN
    have ha := hw.finite ht hσ' e hκ hκ' hF.measurable h0
    have h := theorem1_extended_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr hp heq'
      (ha.extended hσ')
    obtain ⟨v, q, hv, hr', heqv, hq, _, hpos, hm, hu, hb, htr⟩ := h
    exact ⟨v, q, hv, hr', heqv, hq, ⟨w, hw.congr hq⟩, hpos, hm, hu, hb, htr⟩
  · have hf := heq'.extend ht.le le_rfl hd hκ hκ' e.orthonormal hF
    obtain ⟨M, v, Q, _, hr0, _⟩ := hf.representative ht hd (kernelSplit_chosen hκ hκ')
      e.orthonormal hF
    have hv : ReferenceVersion r v t c := ⟨hr0.traceReference hc, hr0.initial, hr0.agree⟩
    have hr' := hv.torus ht.le hr
    have heqv := (hv.equation ht.le heq').spaceTime ht le_rfl hr' hp hκ hκ' e.orthonormal hF
    have hu := mt (hv.initial_kl ht.le hN hw.toProbabilityData).1.mp h0
    obtain ⟨q, hq, hpos, hm⟩ := hw.toProbabilityData.version
    refine ⟨v, q, hv, hr', heqv, hq, ⟨w, hw.congr hq⟩, hpos, fun s _ => hm s,
      FirstOrder.extendedUpper_congr hv hq, ?_, fun hfin => (hu hfin).elim⟩
    intro s _
    rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp hu)]
    exact le_top

/-- Theorem 1 under the finite-exponent Sobolev hypothesis of the paper.
The two equations and the entropy inequality concern only the original
densities, field and kernel. -/
theorem theorem1_compact
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation κ F r e σ t)
    (hsol : EntropySolution ρ e F f κ σN t) :
    Theorem1 ρ r e F f κ t σ σN c :=
  theorem1_compact_of_exponent hN ht hσ hσN hc e hκ hκ' hF hr (referenceExponent_mem d)
    heq hsol

/-- The displayed relative entropy inequality for the input densities. -/
theorem Theorem1.inequality (h : Theorem1 ρ r e F f κ t σ σN c S) :
    let M := FirstOrder.coefficient ρ r f t σ σN c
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

/-- The original densities obey the bound on the full closed interval
if their values are prescribed by continuous traces. -/
theorem Theorem1.continuous (h : Theorem1 ρ r e F f κ t σ σN c S)
    (ht : 0 < t) (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρ : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s := by
  obtain ⟨v, q, hv, _, _, _, _, _, _, _, hb, htr⟩ := h
  intro s hs
  by_cases h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞
  · have he := (htr h0).eq_of_jointConvergence hs
      (p := ρ s) fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
    rw [← hv.eq_of_continuous ht hr hv.agree hs, ← particleKL_congr he (ae_eq_refl (v s))]
    exact hb s hs
  · rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp h0)]
    exact le_top

end JabinWang
