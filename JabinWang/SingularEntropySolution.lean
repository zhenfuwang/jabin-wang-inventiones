import JabinWang.CoordinateTrace
import JabinWang.FisherScore
import JabinWang.KernelPairings
import JabinWang.JointLiouville

/-!
# Definition 2 for the decomposed singular interaction

Smooth functions of the whole configuration determine the time traces.
Sums of smooth one-body space-time tests allow time-dependent entropy
tests. Both use the same drift in the centered form of equation (6).
The Fisher integral has its unweighted form from (8).
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A stationary test of the full configuration and its particle gradients. -/
noncomputable def configurationTest (e : Fin d → E) (φ : (Fin N → Cell d) → ℝ) :
    TestData (Fin N → Cell d) E N where
  value _ := φ
  dt _ := 0
  grad i z := ∑ j, fderiv ℝ φ z.2 (Pi.single i (Pi.single j 1)) • e j

/-- Evaluate the same distributional drift on a single time slice. -/
noncomputable def configurationDrift (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (R : ReferenceEquation (Cell d) E)
    (φ : (Fin N → Cell d) → ℝ) (s : ℝ) : ℝ :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := (m.withDensity (fun x => ENNReal.ofReal (ρ s x))).map (Prod.mk s)
  liouvilleDrift μ (torusVolume d) r P e (densityScore ρ w) R (torusTests N e)
    (configurationTest e φ)

/-- The weak formulation with the integration by parts convention for
singular kernels. The empirical divergence acts through its bounded
vector potential, which vanishes on the diagonal. -/
structure SingularEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (σN t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  initial : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => torusVolume d)
  entropy : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s
  joint : JointLiouvilleEquation ρ (configurationDrift ρ r P e w R) σN t
  weak : ∀ φ, (torusTests N e).admissible φ →
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    WeakTimeBalance (fun s => weakPairing m (ρ s) (φ.value s))
      (fun s => let μ := particleLaw m ρ s
                (∫ z, φ.dt z ∂μ) +
                  particleDrift (torusVolume d) ρ r P e (densityScore ρ w) R (torusTests N e) s φ +
                  σN * testTrace μ ((torusTests N e).hessian φ)) t
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    logPairing m (ρ s) (ρ s) + σN * (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2
      ∂(volume.restrict (Ioc 0 s)).prod m) ≤
    logPairing m (ρ 0) (ρ 0) - (∫ z, liftSum N R.divF z ∂particleLaw m ρ s) -
      empiricalDivergence ρ (densityScore ρ w) e P s

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {σN t : ℝ}

/-- The trace identity and the weighted Fisher term follow from the
weak gradient and its unweighted Fisher integral. -/
theorem SingularEntropySolution.onTests (h : SingularEntropySolution ρ r w e P R σN t)
    (he : Orthonormal ℝ e) :
    EntropySolutionOnTests (torusVolume d) ρ (densityScore ρ w) σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e (densityScore ρ w) R (torusTests N e)) R.divF
      (empiricalDivergence ρ (densityScore ρ w) e P) := by
  refine ⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, ?_, h.weak, ?_, ?_⟩
  · exact h.gradient.mono fun _ hs => (hs.score h.measurable h.nonneg).1
  · intro φ hφ
    filter_upwards [h.gradient, ae_restrict_mem measurableSet_Icc] with s hs hst
    haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
      particleLaw_finite h.measurable h.nonneg (fun q hq => h.mass q (Icc_subset_Icc_right hst.2 hq))
    obtain ⟨hu, hw⟩ := hs.score h.measurable h.nonneg
    exact hw.gradient hu he (particleLaw_time _ ρ s) φ hφ
  · unfold EntropyDissipation
    filter_upwards [h.dissipation] with s hs
    rw [scoreEnergy_densityScore h.measurable h.nonneg]
    exact hs

end JabinWang
