import JabinWang.Definition2
import JabinWang.TorusLogTest
import JabinWang.EntropyTimeIntegrable

/-!
# Theorem 1 for entropy solutions tested on the flat torus

The hypotheses use smooth periodic tests and separate exceptional time
sets for each test. The logarithm of the product need not be smooth. Its
mollifications yield one countable family for the entire time interval.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t β σ σN K E₀ D c G A : ℝ}

/-- The torus estimate depends only on the admissibility of one sequence
and its weighted closure at each time. -/
theorem theorem1_torus_of_closure_ae
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hlog : Measurable (fun z : ℝ × Cell d => Real.log (r z.1 z.2)))
    (hbounded : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C)
    (hadm : ∀ n, (torusTests N e).admissible (torusLogSequence N r e n))
    (hcl : ∀ s ∈ Icc 0 t, LogTestClosure (torusVolume d) ρ r P e R
      ((torusTests N e).along (torusLogSequence N r e)) s)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
        (theorem1Constant d β E₀ D c G A) K σ σN s := by
  have hr : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x := fun s hs x => hc.trans_le ((href s hs).1 x)
  have hw := hsol.weakSteps ht hadm hcl hdata
  obtain ⟨B, hb⟩ := hbounded
  have hH := particleEntropy_intervalIntegrable ht hβ hσ hD he hsol.measurable hsol.nonneg
    hsol.mass hr hlog (fun q _ x => hb (q, x)) (fun s hs => (hP s hs).firstOrder) hdiv hw
  exact theorem1_of_ae_weak_testing hN ht hβ hσ hK hE hD hc hA he hsol.measurable
    hsol.nonneg hsol.mass href hsol.initial h₀ hP hH hdiv hw

/-- Conditional estimate with the almost-everywhere time quantifier of
Definition 2. The entropy curve, the interaction and the integrated
Fisher information have no separate time integrability hypotheses. -/
theorem theorem1_torus_ae
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusLogRegularity ρ r P e R t)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
        (theorem1Constant d β E₀ D c G A) K σ σN s := by
  let S := torusLogSequence N r e
  have hadm : ∀ n, (torusTests N e).admissible (S n) := hreg.derivatives.admissible e N
  have hr : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x := fun s hs x => hc.trans_le ((href s hs).1 x)
  have hcl (s : ℝ) (hs : s ∈ Icc 0 t) :
      LogTestClosure (torusVolume d) ρ r P e R ((torusTests N e).along S) s :=
    hreg.closure_for (fun n => ⟨n, rfl⟩) rfl he hs hsol.measurable hsol.nonneg hsol.mass hr
  exact theorem1_torus_of_closure_ae hN ht hβ hσ hK hE hD hc hA he href h₀ hP hdiv hsol
    hreg.derivatives.continuous.measurable hreg.bounded hadm hcl hdata

/-- A lower semicontinuous entropy representative satisfies the same
bound at every time, including the last time. At zero duration the
inequality follows algebraically from the initial value. -/
theorem theorem1_torus
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusLogRegularity ρ r P e R t)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s))
    (hlsc : LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (ρ s) (r s))
      (Icc 0 t)) :
    ∀ s ∈ Icc 0 t, particleEntropy (torusVolume d) (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
        (theorem1Constant d β E₀ D c G A) K σ σN s := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    intro s hs
    have hs0 := le_antisymm hs.2 hs.1
    have hM : 0 ≤ theorem1Constant d β E₀ D c G A := by
      unfold theorem1Constant diffusionConstant
      exact le_trans (by positivity) (le_max_left _ _)
    rw [hs0, entropyUpperBound, mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero, mul_one]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · exact le_of_ae_le_Icc hpos hlsc (by unfold entropyUpperBound; fun_prop)
      (theorem1_torus_ae hN ht hβ hσ hK hE hD hc hA he href h₀ hP hdiv hsol hreg hdata)

end JabinWang
