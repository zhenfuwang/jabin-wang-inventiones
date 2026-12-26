import JabinWang.WeakEntropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytic inputs to the relative entropy estimate

The fields `u` and `v` stand for the particle and reference scores.
All score integrals use the particle density on the actual time interval.
The weak PDE identities are hypotheses of the reduction.
-/

namespace JabinWang
open MeasureTheory Set

variable {Y E : Type*} [MeasurableSpace Y] {N : ℕ}

/-- Space-time measure with density `ρ` on the interval from zero to `s`. -/
noncomputable def particleLaw (ν : Measure Y) (ρ : ℝ → Y → ℝ) (s : ℝ) : Measure (ℝ × Y) :=
  ((volume.restrict (Ioc 0 s)).prod ν).withDensity fun z => ENNReal.ofReal (ρ z.1 z.2)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inputs to Lemma 2 up to time `s`. Here `I` is the signed interaction per
particle, `F` the relative Fisher information per particle, and `R` an upper
bound as in (31). The first two scalar relations in `weak` are (8) and the
test identity after (28). The last two identify the Laplacian term by
parts and the time integral of the interactions. -/
structure EntropyStep (ν : Measure Y) (ρ r : ℝ → Y → ℝ)
    (u v : Fin N → ℝ × Y → E) (I F : ℝ → ℝ) (σ σN s R : ℝ) : Prop where
  endpoint : EntropyEndpoint ν (ρ s) (r s)
  particle : ∀ i, MemLp (u i) 2 (particleLaw ν ρ s)
  reference : ∀ i, MemLp (v i) 2 (particleLaw ν ρ s)
  budget : (scoreEnergy (particleLaw ν ρ s) u + 2 * scoreEnergy (particleLaw ν ρ s) v) / N ≤ R
  fisher : scoreEnergy (particleLaw ν ρ s) (u - v) / N = ∫ w in (0 : ℝ)..s, F w
  weak : ∃ divF divEmp divMean force L : ℝ,
    logPairing ν (ρ s) (ρ s) + σN * scoreEnergy (particleLaw ν ρ s) u ≤
      logPairing ν (ρ 0) (ρ 0) - divF - divEmp / N ∧
    logPairing ν (ρ s) (r s) = logPairing ν (ρ 0) (r 0) + force / N - divF - divMean / N +
      σ * L - σN * scoreCross (particleLaw ν ρ s) u v ∧
    L = scoreEnergy (particleLaw ν ρ s) v - scoreCross (particleLaw ν ρ s) u v ∧
    (divMean - divEmp - force) / (N : ℝ) ^ 2 = ∫ w in (0 : ℝ)..s, I w

/-- Lemma 2 with the analytic inputs grouped by time interval. -/
theorem EntropyStep.balance {ν : Measure Y} {ρ r : ℝ → Y → ℝ}
    {u v : Fin N → ℝ × Y → E} {I F : ℝ → ℝ} {σ σN s R β : ℝ}
    (h : EntropyStep ν ρ r u v I F σ σN s R) (h₀ : EntropyEndpoint ν (ρ 0) (r 0))
    (hN : 0 < N) (hσ : β ≤ σN) :
    normalizedRelativeEntropy N ν (ρ s) (r s) ≤
      normalizedRelativeEntropy N ν (ρ 0) (r 0) + |σ - σN| * R +
        ((∫ w in (0 : ℝ)..s, I w) - β * ∫ w in (0 : ℝ)..s, F w) := by
  obtain ⟨_, _, _, _, _, hdiss, htest, hibp, hi⟩ := h.weak
  have hb := entropy_balance_of_weak_identities h₀ h.endpoint hdiss htest hN
    h.particle h.reference hibp hσ h.budget
  rwa [hi, h.fisher] at hb

end JabinWang
