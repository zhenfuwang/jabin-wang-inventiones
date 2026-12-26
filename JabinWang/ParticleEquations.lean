import JabinWang.ParticleAction
import JabinWang.ParticleSlice

/-!
# Particle equations with the uncentered interaction

Both families of tests use the same empirical potentials and the
external field. The action at an individual time determines the particle
traces. Its time-integrated counterpart permits moving one-body tests.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action of (6) on a test of all particle positions at one time. -/
noncomputable def uncenteredConfiguration (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (F : Cell d → E)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (φ : (Fin N → Cell d) → ℝ) (s : ℝ) : ℝ :=
  uncenteredDrift (particleSlice ρ s) F W U e (densityScore ρ w) (configurationTest e φ)

/-- The same action on a time-dependent sum of one-body tests. -/
def MovingParticleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (F : Cell d → E)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ) (σN t : ℝ) : Prop :=
  ∀ φ, (torusTests N e).admissible φ →
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    WeakTimeBalance (fun s => weakPairing m (ρ s) (φ.value s))
      (fun s => let μ := particleLaw m ρ s
                (∫ z, φ.dt z ∂μ) + uncenteredDrift μ F W U e (densityScore ρ w) φ +
                  σN * testTrace μ ((torusTests N e).hessian φ)) t

theorem WeakTimeBalance.congr_primitive {p A B : ℝ → ℝ} {t : ℝ}
    (h : WeakTimeBalance p A t)
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 t), B s = A s) : WeakTimeBalance p B t := by
  obtain ⟨hp, f, hf, ha, ht⟩ := h
  exact ⟨hp, f, hf, he.and ha |>.mono fun _ hx => hx.1.trans hx.2, ht⟩

/-- Each spatial test may have its own exceptional set of times. -/
theorem JointLiouvilleEquation.congr_drift {ρ : ℝ → (Fin N → Cell d) → ℝ}
    {A B : ((Fin N → Cell d) → ℝ) → ℝ → ℝ} {t σN : ℝ}
    (h : JointLiouvilleEquation ρ A σN t) (ht : 0 ≤ t)
    (he : ∀ φ, JointPeriodicTest φ → ∀ᵐ s ∂volume.restrict (Icc 0 t), B φ s = A φ s) :
    JointLiouvilleEquation ρ B σN t := by
  intro φ hφ
  obtain ⟨hi, hw⟩ := h φ hφ
  refine ⟨?_, fun η hη hend => ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hi ⊢
    exact hi.congr ((he φ hφ).mono fun _ hs => hs.symm)
  · rw [hw η hη hend]
    apply congrArg Neg.neg
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [he φ hφ] with s hs
    rw [hs]

end JabinWang
