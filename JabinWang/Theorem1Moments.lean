import JabinWang.Theorem1Torus
import JabinWang.TorusLogMoments
import JabinWang.EntropyTraces

/-!
# Theorem 1 with reference moments and weakly continuous joint traces

The reference derivative bounds are independent of the particle law.
The pointwise theorem also proves finiteness of the entropy integral at
every endpoint and lower semicontinuity of the chosen representative.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t β σ σN K E₀ D c G A : ℝ}

/-- The almost-everywhere estimate from the local exponential moments of
the reference derivatives, using (8) for the weighted approximation. -/
theorem theorem1_torus_moments_ae
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusLogMoments r P e R)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
        (theorem1Constant d β E₀ D c G A) K σ σN s := by
  let S := torusLogSequence N r e
  have hadm : ∀ n, (torusTests N e).admissible (S n) := hreg.derivatives.admissible e N
  have hr : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x := fun s hs x => hc.trans_le ((href s hs).1 x)
  have hlim := hreg.limits hβ hσ hD he hP hdiv hsol hdata
  have hcl (s : ℝ) (hs : s ∈ Icc 0 t) :
      LogTestClosure (torusVolume d) ρ r P e R ((torusTests N e).along S) s :=
    torus_closure_of_limits hreg.derivatives hreg.bounded hreg.gradient
      (hlim.restrict hs.2) (fun n => ⟨n, rfl⟩) rfl he hs hsol.measurable hsol.nonneg hsol.mass hr
  exact theorem1_torus_of_closure_ae hN ht hβ hσ hK hE hD hc hA he href h₀ hP hdiv hsol
    hreg.derivatives.continuous.measurable hreg.bounded hadm hcl hdata

/-- Equation (11) at all times. Only smooth periodic pairings of the
joint law need a continuous representative. -/
theorem theorem1_torus_moments
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusLogMoments r P e R)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s))
    (htrace : JointTraceContinuous ρ t) :
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (ρ s) (r s)) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d) ∧
      particleEntropy (torusVolume d) (ρ s) (r s) ≤
        entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (theorem1Constant d β E₀ D c G A) K σ σN s := by
  have htr : EntropyTraces ρ r t :=
    ⟨hsol.measurable, hsol.nonneg, hsol.mass,
      fun s hs => ⟨fun x => hc.trans_le ((href s hs).1 x), (href s hs).2⟩,
      htrace, hreg.derivatives.continuous, hreg.bounded⟩
  suffices h : ∀ s ∈ Icc 0 t, Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d) ∧
      particleEntropy (torusVolume d) (ρ s) (r s) ≤
        entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (theorem1Constant d β E₀ D c G A) K σ σN s from
    ⟨htr.lowerSemicontinuousOn hN (fun s hs => (h s hs).1), h⟩
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    intro s hs
    have hs0 := le_antisymm hs.2 hs.1
    subst s
    constructor
    · obtain ⟨C, hb⟩ := hreg.bounded
      exact integrable_product_log_ratio (hsol.nonneg 0) (hsol.mass 0 hs) hsol.initial
        (htr.reference 0 hs).1 (href 0 hs).2.1 (fun y => hb (0, y))
    have hM : 0 ≤ theorem1Constant d β E₀ D c G A := by
      unfold theorem1Constant diffusionConstant
      exact le_trans (by positivity) (le_max_left _ _)
    rw [entropyUpperBound, mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero, mul_one]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · exact htr.extend hN hpos (by unfold entropyUpperBound; fun_prop) hsol.entropy
      (theorem1_torus_moments_ae hN ht hβ hσ hK hE hD hc hA he href h₀ hP hdiv hsol hreg hdata)

end JabinWang
