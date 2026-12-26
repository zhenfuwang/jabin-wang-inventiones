import JabinWang.ScoreBudget

/-!
# Relative entropy from weak identities and bounded potentials

The base measure is normalized, as on the unit torus. The nonnegativity
of the terminal entropy bounds the drop by the initial entropy. The
energy and Fisher inputs to `EntropyStep` then follow from the weak data.
-/

namespace JabinWang
open MeasureTheory Set

/-- Integrated terms in (8) and the logarithmic test following (28).
The two kernel divergences and the force are unnormalized double sums. -/
structure WeakIntegrals where
  divF : ℝ
  divEmp : ℝ
  divMean : ℝ
  force : ℝ
  laplacian : ℝ

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ}

/-- Weak PDE input at an endpoint. The empirical divergence is paired
with the particle score using the bounded representative `w`. -/
structure WeakFieldStep (ν : Measure Y) (ρ r : ℝ → Y → ℝ)
    (u v w : Fin N → ℝ × Y → E) (I : ℝ → ℝ) (σ σN s D : ℝ) (J : WeakIntegrals) : Prop where
  endpoint : EntropyEndpoint ν (ρ s) (r s)
  particle : ∀ i, MemLp (u i) 2 (particleLaw ν ρ s)
  reference : ∀ i, MemLp (v i) 2 (particleLaw ν ρ s)
  potential : ∀ i, MemLp (w i) 2 (particleLaw ν ρ s)
  external : -J.divF ≤ N * s * D
  divergence : -(J.divEmp / N) = scoreCross (particleLaw ν ρ s) u w
  dissipation : logPairing ν (ρ s) (ρ s) + σN * scoreEnergy (particleLaw ν ρ s) u ≤
    logPairing ν (ρ 0) (ρ 0) - J.divF - J.divEmp / N
  test : logPairing ν (ρ s) (r s) = logPairing ν (ρ 0) (r 0) + J.force / N - J.divF -
    J.divMean / N + σ * J.laplacian - σN * scoreCross (particleLaw ν ρ s) u v
  by_parts : J.laplacian = scoreEnergy (particleLaw ν ρ s) v - scoreCross (particleLaw ν ρ s) u v
  interaction : (J.divMean - J.divEmp - J.force) / (N : ℝ) ^ 2 = ∫ q in (0 : ℝ)..s, I q

/-- Obtain the required coefficient of the viscosity error and identify
the integrated Fisher term, without assuming either quantity as input. -/
theorem WeakFieldStep.toEntropyStep {ν : Measure Y} [IsProbabilityMeasure ν]
    {ρ r : ℝ → Y → ℝ} {u v w : Fin N → ℝ × Y → E} {I : ℝ → ℝ} {J : WeakIntegrals}
    {d : ℕ} {σ σN s β D E₀ L K M : ℝ}
    (h : WeakFieldStep ν ρ r u v w I σ σN s D J)
    (hN : 0 < N) (hs : 0 ≤ s) (hβ : 0 < β) (hσ : β ≤ σN)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hM : diffusionConstant d β E₀ L D ≤ M)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 s, (∫ x, ρ q x ∂ν) = 1)
    (h₀ : logPairing ν (ρ 0) (ρ 0) ≤ N * E₀)
    (hv : ∀ i q, q ∈ Icc 0 s → ∀ x, ‖v i (q, x)‖ ≤ L)
    (hw : ∀ i q, q ∈ Icc 0 s → ∀ x, ‖w i (q, x)‖ ≤ d * K) :
    EntropyStep ν ρ r u v I (spatialFisher ν ρ (u - v)) σ σN s
      (M * (1 + s * (1 + K ^ 2))) := by
  have hp : FiniteEntropyDensity ν (ρ s) :=
    ⟨h.endpoint.nonneg, hmass s (right_mem_Icc.mpr hs), h.endpoint.entropy⟩
  have hpos : 0 ≤ logPairing ν (ρ s) (ρ s) := by
    simpa [normalizedEntropy, logPairing] using hp.normalizedEntropy_nonneg 1
  have hdrop := (sub_le_self _ hpos).trans h₀
  have ha := particle_energy_bound hβ hσ h.particle h.potential hdrop h.external
    (scoreEnergy_le_of_bound hs hm hρ hmass h.potential hw) h.divergence h.dissipation
  have hb := scoreEnergy_le_of_bound hs hm hρ hmass h.reference hv
  exact ⟨h.endpoint, h.particle, h.reference,
    uniform_score_budget hN hs hβ hσ hE hD hM ha hb,
    (scoreEnergy_sub_eq_integral_spatialFisher hs hm hρ h.particle h.reference).1,
    J.divF, J.divEmp, J.divMean, J.force, J.laplacian, h.dissipation, h.test, h.by_parts,
    h.interaction⟩

end JabinWang
