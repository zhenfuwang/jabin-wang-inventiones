import JabinWang.Theorem1Moments
import JabinWang.LogReference
import JabinWang.DistributionalTrace
import JabinWang.ReferenceGrowth

/-!
# Theorem 1 from bounds on the reference density

The weak logarithmic identities, the weighted approximations, and the
time integrability of entropy are conclusions of the preceding lemmas.
Only the pointwise statement for a specified joint density uses continuity
of its joint traces. For one test the time equation supplies its own trace.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t β σ σN K E₀ D c G A : ℝ}

/-- Conditional Theorem 1 at every time on the closed interval, with
weak derivatives specified for the original density. -/
theorem theorem1_torus_reference
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusReferenceMoments r P R)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s))
    (htrace : JointTraceContinuous ρ t) :
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (ρ s) (r s)) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d) ∧
      particleEntropy (torusVolume d) (ρ s) (r s) ≤
        entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (theorem1Constant d β E₀ D c G A) K σ σN s := by
  have href' : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧
      (∫ x, r s x ∂torusVolume d) = 1 := fun s hs =>
    ⟨(href s hs).1, hreg.derivatives.continuous.measurable.of_uncurry_left, (href s hs).2⟩
  exact theorem1_torus_moments hN ht hβ hσ hK hE hD hc hA he href' h₀ hP hdiv hsol
    (hreg.log he) hdata htrace

/-- For a single smooth joint test, the weak time balance suffices for
a dual inequality at every endpoint. This statement does not require
the original density at exceptional times to represent the trace. -/
theorem theorem1_torus_test_trace
    (hN : 0 < N) (ht : 0 < t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusReferenceMoments r P R)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s))
    {φ : (Fin N → Cell d) → ℝ} {F : ℝ → ℝ} (hφ : JointPeriodicTest φ)
    (hφtime : WeakTimeBalance
      (fun s => ∫ x, ρ s x * φ x ∂Measure.pi (fun _ => torusVolume d)) F t) :
    ∃ p, DistributionalTrace (fun s => ∫ x, ρ s x * φ x ∂Measure.pi (fun _ => torusVolume d))
      F p t ∧ ∀ s ∈ Icc 0 t,
      p s + 1 - (∫ x, productDensity N (r s) x * Real.exp (φ x)
        ∂Measure.pi (fun _ => torusVolume d)) ≤
        entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (theorem1Constant d β E₀ D c G A) K σ σN s * N := by
  have href' : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧
      (∫ x, r s x ∂torusVolume d) = 1 := fun s hs =>
    ⟨(href s hs).1, hreg.derivatives.continuous.measurable.of_uncurry_left, (href s hs).2⟩
  obtain ⟨p, hp⟩ := hφtime.exists_trace ht.le
  have hl := hreg.log he
  have hae := theorem1_torus_moments_ae hN ht.le hβ hσ hK hE hD hc hA he href' h₀ hP hdiv hsol
    hl hdata
  exact ⟨p, hp, hp.entropyTest_le hφ hN ht (by unfold entropyUpperBound; fun_prop)
    hsol.nonneg hsol.mass (fun s hs => ⟨fun x => hc.trans_le ((href s hs).1 x), (href' s hs).2⟩)
    hl.derivatives.continuous hl.bounded hsol.entropy hae⟩

end JabinWang
