import JabinWang.KernelDrift
import JabinWang.LawRelative

/-!
# Kernel actions in the particle equations

All three interaction terms are defined directly from the distribution.
On the good time slices, the derivative and Fisher information in
Definition 2 suffice to compute them from any bounded decomposition.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action of (6) on a test of all particle positions at one time. -/
noncomputable def kernelConfiguration (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E)
    (κ : KernelDistribution d)
    (φ : (Fin N → Cell d) → ℝ) (s : ℝ) : ℝ :=
  kernelParticleDrift (particleSlice ρ s) F κ e (configurationTest e φ)

/-- The same action on a time-dependent sum of one-body tests. -/
def MovingKernelEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop :=
  ∀ φ, (torusTests N e).admissible φ →
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    WeakTimeBalance (fun s => weakPairing m (ρ s) (φ.value s))
      (fun s => let μ := particleLaw m ρ s
                (∫ z, φ.dt z ∂μ) + kernelParticleDrift μ F κ e φ +
                  σN * testTrace μ ((torusTests N e).hessian φ)) t

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {t : ℝ}
  {κ : KernelDistribution d} {K : ℝ}

/-- The three regularized actions agree with their expressions in any
bounded potentials, on a common set of full measure in time. -/
theorem KernelSplit.particle_equations (hk : KernelSplit κ W U K)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
      (∀ φ, JointPeriodicTest φ →
        kernelConfiguration ρ e F κ φ s = uncenteredConfiguration ρ w e F W U φ s) ∧
      (∀ T, (torusTests N e).admissible T →
        kernelParticleDrift μ F κ e T = uncenteredDrift μ F W U e (densityScore ρ w) T) ∧
      kernelParticleDivergence μ κ =
        empiricalDivergence ρ (densityScore ρ w) e (kernelFields 0 U 0 0) s := by
  filter_upwards [relativeTests_particleSlice hm hp hmass he hf hg,
    relativeTests_particleLaw hm hp hmass he hf hg, ae_restrict_mem measurableSet_Icc]
    with s hs hi hst
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI := particleSlice_finite (hp s) (hmass s hst)
  haveI : IsFiniteMeasure (particleLaw m ρ s) := particleLaw_finite hm hp
    (fun q hq => hmass q (Icc_subset_Icc_right hst.2 hq))
  have ha : RelativeAC (particleSlice ρ s) := fun i l hil => relative_ae_particleSlice ρ s i l hil
  have hb : RelativeAC (particleLaw m ρ s) := fun i l hil => relative_ae_particleLaw ρ s i l hil
  obtain ⟨hu, hr, ht⟩ := hi
  refine ⟨fun φ hφ => ?_, fun T hT => ?_, hk.divergence_eq hb hu hr⟩
  · obtain ⟨hv, hH, hw⟩ := hs _ (.inl ⟨φ, hφ, rfl⟩)
    exact hk.drift_eq ha hv hH hw
  · obtain ⟨hv, hH, hw⟩ := ht T (.inr hT)
    exact hk.drift_eq hb hv hH hw

end JabinWang
