import JabinWang.QuadraticKL

/-!
# Theorem 1 with a quadratic diffusivity error

Use the same two weak equations and Definition 2. For this estimate
the particle diffusivity must be positive but it may be smaller than
the reference diffusivity. The coefficient uses neither the entropy
nor the size of the external divergence. These still enter the
justification of weak testing in the finite case.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {S : Set ℝ}

/-- Choose the reference before choosing the number of particles or
their diffusivity. The same representatives satisfy (8) and the
quadratic bound at every time in the closed interval. -/
structure QuadraticTheorem1 (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (t σ c : ℝ) (S : Set ℝ := Ici 1) : Prop extends ReferenceVersion r v t c where
  regularity : TorusReference v t c S
  equation : SpaceTimeFluxEquation κ F v e σ t
  estimate : ∀ {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {σN : ℝ},
    0 < N → 0 < σN → EntropySolution ρ e F f κ σN t →
    ∃ q w, ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f κ σN t ∧
      ClosedEntropySolution q w e F f κ σN t ∧ QuadraticEstimate ρ q r v κ t σ σN c ∧
      (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
        ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t σN σ σN c))

theorem theorem1_quadratic_uniform (ht : 0 < t) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c S)
    (hp : referenceExponent d ∈ S) (heq : CompactFluxEquation κ F r e σ t) :
    ∃ v, QuadraticTheorem1 r v e F f κ t σ c S := by
  have h := (hr.data hp).1
  have hi := heq.interior ht.le h
  have hf := hi.extend ht.le le_rfl h hk hd e.orthonormal hF
  obtain ⟨_, v, _, _, hrv, _⟩ := hf.representative ht h (kernelSplit_chosen hk hd)
    e.orthonormal hF
  have hv : ReferenceVersion r v t c := ⟨hrv.traceReference hc, hrv.initial, hrv.agree⟩
  have hr' := hv.torus ht.le hr
  refine ⟨v, hv, hr', (hv.equation ht.le hi).spaceTime ht le_rfl hr' hp hk hd
    e.orthonormal hF, ?_⟩
  intro N ρ σN hN hσN hsol
  obtain ⟨w, hw⟩ := hsol
  have hex : ∃ q, ParticleVersion ρ q t ∧ ClosedEntropySolution q w e F f κ σN t ∧
      (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
        ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t σN σ σN c)) := by
    by_cases h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞
    · obtain ⟨q, hq, hclosed, htr⟩ :=
        hw.quadratic_traces hN ht hσN le_rfl hc e hk hd hF hr hp hi hv h0
      exact ⟨q, hq, hclosed, fun _ => htr⟩
    · have ha := mt (hv.initial_kl ht.le hN hw.toProbabilityData).1.mpr h0
      obtain ⟨q, hq, hpos, hm⟩ := hw.toProbabilityData.version
      exact ⟨q, hq, hw.closed ht hσN e hk hd hF hq hpos (fun s _ => hm s)
        (fun hi => (ha hi).elim), fun hi => (h0 hi).elim⟩
  obtain ⟨q, hq, hclosed, htr⟩ := hex
  exact ⟨q, w, hq, hw, hclosed,
    quadraticEstimate_of_traces hN ht.le hv hw.toProbabilityData htr, htr⟩

/-- A quadratic alternative to the displayed inequality of Theorem 1.
Use any common lower bound θ on particle diffusion when comparing
systems with different particle counts. -/
theorem theorem1_quadratic (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation κ F r e σ t)
    (hsol : EntropySolution ρ e F f κ σN t) :
    let G := FirstOrder.size r t
    let L := d * (G / c)
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∃ v q w, ReferenceVersion r v t c ∧ TorusReference v t c ∧ SpaceTimeFluxEquation κ F v e σ t ∧
      ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f κ σN t ∧
      ClosedEntropySolution q w e F f κ σN t ∧
      ∀ θ, 0 < θ → θ ≤ σN → ∀ s ∈ Icc 0 t,
        particleKL (torusVolume d) (q s) (v s) + 1 / N ≤
          ENNReal.ofReal (Real.exp (FirstOrder.quadraticGrowth κ θ c G * s)) *
            (H₀ + 1 / N + ENNReal.ofReal ((σ - σN) ^ 2 / (2 * σN) * L ^ 2 * s)) := by
  intro G L H₀
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr (referenceExponent_mem d) heq
  obtain ⟨q, w, hp, hw, hcl, hu, _⟩ := hv.estimate hN hσN hsol
  exact ⟨v, q, w, hv.toReferenceVersion, hv.regularity, hv.equation, hp, hw, hcl, hu⟩

/-- If the supplied densities have continuous traces, no change of
representatives is needed, including at the terminal time. -/
theorem QuadraticTheorem1.of_continuous {e : Fin d → E}
    (h : QuadraticTheorem1 r v e F f κ t σ c S)
    (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (hsol : EntropySolution ρ e F f κ σN t)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρ : JointTraceContinuous ρ t) :
    QuadraticEstimate ρ ρ r r κ t σ σN c := by
  obtain ⟨q, _, _, _, _, hu, htr⟩ := h.estimate hN hσN hsol
  unfold QuadraticEstimate
  intro G L H₀ θ hθ hle s hs
  by_cases hi : H₀ = ∞
  · rw [hi, top_add, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  have he := (htr hi).eq_of_jointConvergence hs (p := ρ s)
    fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
  rw [← h.eq_of_continuous ht hr h.agree hs, ← particleKL_congr he (ae_eq_refl (v s))]
  exact hu θ hθ hle s hs

end JabinWang
