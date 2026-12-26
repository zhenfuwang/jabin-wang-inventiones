import JabinWang.TorusLogTest
import JabinWang.WeightedSmoothing
import JabinWang.SpaceTimeEntropy

/-!
# Closing the logarithmic test using exponential moments

The hypotheses on the reference density do not mention the particle law.
Estimate (8) supplies the space-time entropy needed to pass from unweighted
exponential moments to the two weighted derivative limits.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The time derivative and Hessian may be unbounded and may have
different exponential rates on the periodic cover. -/
structure TorusLogMoments (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E)
    (R : ReferenceEquation (Cell d) E) : Prop where
  derivatives : PeriodicDerivatives (fun z => Real.log (r z.1 z.2))
    (ParticleTest.logData r P e R).dt (logComponent r P) (ParticleTest.logData r P e R).hessian
  bounded : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C
  gradient : ∃ B, ∀ j z, ‖logComponent r P j z‖ ≤ B
  time : HasLocalExpMoment (ParticleTest.logData r P e R).dt
  hessian : ∀ k, HasLocalExpMoment ((ParticleTest.logData r P e R).hessian k)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t β σ σN K E₀ D c G A : ℝ}

/-- Restrict convergence at the final time to any shorter time interval. -/
theorem LogDerivativeLimits.restrict {s : ℝ} (h : LogDerivativeLimits ρ r P e R t)
    (hst : s ≤ t) : LogDerivativeLimits ρ r P e R s := by
  intro i
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hle : (particleLaw m ρ s).map (timePosition i) ≤
      (particleLaw m ρ t).map (timePosition i) :=
    Measure.map_mono (particleLaw_mono m ρ hst)
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact ⟨(h i).1.mono_measure hle, fun k => ((h i).2 k).mono_measure hle⟩

/-- Entropy dissipation gives weighted convergence before the logarithmic
test is used in the weak equation. -/
theorem TorusLogMoments.limits (h : TorusLogMoments r P e R)
    {T : LiouvilleTests (Cell d) E N d}
    {drift : ℝ → TestData (Fin N → Cell d) E N → ℝ}
    (hβ : 0 < β) (hσ : β ≤ σN) (hD : 0 ≤ D) (he : Orthonormal ℝ e)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t T drift R.divF δ)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s)) :
    LogDerivativeLimits ρ r P e R t := by
  obtain ⟨hi, hent⟩ := hsol.spaceTime hβ hσ hD he (fun s hs => (hP s hs).firstOrder) hdiv hdata
  intro i
  exact ⟨smoothSeq_weighted i h.derivatives.time_integrable h.time hsol.nonneg hi hent,
    fun k => smoothSeq_weighted i (h.derivatives.hess_integrable k) (h.hessian k)
      hsol.nonneg hi hent⟩

end JabinWang
