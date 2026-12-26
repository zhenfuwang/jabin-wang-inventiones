import JabinWang.FunctionDissipation
import JabinWang.IntegrableFlux
import JabinWang.Theorem1Closed

/-!
# Closed-interval conclusions for ordinary kernels

The selected representatives solve the original equations with ordinary
integrals. The entropy bound holds also at the last time. The ordinary
form of (8) holds whenever its divergence terms are integrable, which
includes every time before the endpoint. No endpoint integrability is
postulated for div K against the particle law.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distribution acting by integration of each component of K. -/
noncomputable def functionKernel (K : Fin d → Cell d → ℝ) : KernelDistribution d :=
  fun i φ => ∫ x, K i x * φ x ∂torusVolume d

/-- A pair of L¹ functions K and D with D = div K in distributions. -/
structure IntegrableKernel (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) : Prop where
  measurable : ∀ i, Measurable (K i)
  periodic : ∀ i, ∀ b : Fin d → ℤ, Function.Periodic (K i) (fun j => (b j : ℝ))
  integrable : ∀ i, Integrable (K i) (torusVolume d)
  divergence : KernelDensity (kernelDiv (functionKernel K)) () D

/-- Simultaneous estimates for representatives, with the same weak
gradient used in the supplied inequality (8). -/
def FunctionEstimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (t σ σN c : ℝ) (S : Set ℝ := Ici 1) : Prop :=
  let κ := functionKernel K
  ∃ v q, ReferenceVersion r v t c ∧ TorusReference v t c S ∧ FunctionFluxEquation K F v e σ t ∧
    ParticleVersion ρ q t ∧ FunctionEntropySolution q w e F f K D σN t ∧
    (∀ s x, 0 ≤ q s x) ∧ (∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
    (∀ s ∈ Icc 0 t, DivergenceIntegrable q D s → FunctionDissipation q w f D σN s) ∧
    FirstOrder.extendedUpper q v κ f t σ σN c = FirstOrder.extendedUpper ρ r κ f t σ σN c ∧
    (∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s) ∧
    (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
      ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c))

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {σ σN s t c : ℝ} {S : Set ℝ}

theorem IntegrableKernel.density (h : IntegrableKernel K D) (i : Fin d) :
    KernelDensity (functionKernel K) i (K i) :=
  ⟨h.measurable i, h.periodic i, h.integrable i, fun _ _ => rfl⟩

theorem ClosedEntropySolution.function_dissipation
    (h : ClosedEntropySolution q w e F f (functionKernel K) σN t)
    (he : Orthonormal ℝ e) (hK : IntegrableKernel K D)
    (hd : NegSobolev (kernelDiv (functionKernel K))) (hs : s ∈ Icc 0 t)
    (hi : DivergenceIntegrable q D s) : FunctionDissipation q w f D σN s := by
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) = ∞
  · simp [FunctionDissipation, h0]
  have hf := fun s hs => (h.finiteAt h0 s hs).fisher
  have hf' : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData q w s :=
    (ae_restrict_mem measurableSet_Icc).mono hf
  have ha := h.toProbabilityData.pairTests he h.gradient hf' hs (hf s hs)
  exact (ha.dissipation_iff hd hK.divergence hi).mpr (h.inequality s hs)

theorem ClosedEstimate.functions (h : ClosedEstimate ρ r w e F f (functionKernel K) t σ σN c S)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hp : referenceExponent d ∈ S)
    (hK : IntegrableKernel K D) (hd : NegSobolev (kernelDiv (functionKernel K)))
    (hsol : FunctionEntropySolution ρ w e F f K D σN t) :
    FunctionEstimate ρ r w e F f K D t σ σN c S := by
  obtain ⟨v, q, hv, hr, heq, hq, hc, hu, hb, htr⟩ := h
  have hfv := (functionFlux_iff_compact hK.density ht (hr.data hp).1).mpr heq.compact
  exact ⟨v, q, hv, hr, hfv, hq, hsol.congr hq, hc.nonneg, hc.mass,
    fun _ hs => hc.function_dissipation he hK hd hs, hu, hb, htr⟩

theorem FunctionEstimate.inequality (h : FunctionEstimate ρ r w e F f K D t σ σN c S) :
    let M := FirstOrder.coefficient ρ r f t σ σN c
    let k := kernelNorm (functionKernel K)
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) ≤
      ENNReal.ofReal (Real.exp (M * (k + k ^ 2) * s)) *
        (H₀ + 1 / N + ENNReal.ofReal (M * (1 + s * (1 + k ^ 2)) * |σ - σN|)) := by
  obtain ⟨v, q, hv, _, _, hq, _, _, _, _, _, hb, _⟩ := h
  filter_upwards [hv.agree, hq.agree, ae_restrict_mem measurableSet_Icc] with s he he' hs
  have ha : r s =ᵐ[torusVolume d] v s := ae_restrict_of_ae he.symm
  rw [particleKL_congr he' ha]
  exact hb s hs

theorem FunctionEstimate.continuous (h : FunctionEstimate ρ r w e F f K D t σ σN c S)
    (ht : 0 < t) (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρ : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r (functionKernel K) f t σ σN c s := by
  obtain ⟨v, q, hv, _, _, _, _, _, _, _, _, hb, htr⟩ := h
  intro s hs
  by_cases h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞
  · have he := (htr h0).eq_of_jointConvergence hs
      (p := ρ s) fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
    rw [← hv.eq_of_continuous ht hr hv.agree hs, ← particleKL_congr he (ae_eq_refl (v s))]
    exact hb s hs
  · rw [FirstOrder.extendedUpper_infinite (not_ne_iff.mp h0)]
    exact le_top

end JabinWang
