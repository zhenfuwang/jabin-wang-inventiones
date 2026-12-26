import JabinWang.DriftSlices
import JabinWang.KernelEquations

/-!
# Disintegration of the singular particle drift

We evaluate both the time integral and the individual time slices
with bounded potentials. This avoids commuting a regularization limit
with a time integral.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {t : ℝ}
  {κ : KernelDistribution d} {K : ℝ}

theorem kernelParticleDrift_time (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F) (hc : ExternalCurrent ρ F e t)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ T, (torusTests N e).admissible T →
      kernelParticleDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) F κ e T =
        ∫ q in (0 : ℝ)..s, kernelParticleDrift (particleSlice ρ q) F κ e T := by
  have hslice := relativeTests_particleSlice hm hp hmass he hf hg
  filter_upwards [relativeTests_particleLaw hm hp hmass he hf hg,
    hc.integrable_field hm hp hF hn, ae_restrict_mem measurableSet_Icc] with s hs hi hst
  intro T hT
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI : IsFiniteMeasure (particleLaw m ρ s) := particleLaw_finite hm hp
    (fun q hq => hmass q (Icc_subset_Icc_right hst.2 hq))
  have ha : RelativeAC (particleLaw m ρ s) := fun i l hil => relative_ae_particleLaw ρ s i l hil
  have hd := hs.2.2 T (.inr hT)
  rw [hk.drift_eq ha hd.1 hd.2.1 hd.2.2, uncenteredDrift_slices hm hp hk hst.1 hi hd]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hst.1, restrict_Ioc_eq_restrict_Icc]
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hst.2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hslice,
    ae_restrict_mem measurableSet_Icc] with q hq ht
  haveI := particleSlice_finite (hp q) (hmass q (hsub ht))
  have hb : RelativeAC (particleSlice ρ q) := fun i l hil => relative_ae_particleSlice ρ q i l hil
  obtain ⟨hv, hH, hw⟩ := hq T (.inr hT)
  exact (hk.drift_eq hb hv hH hw).symm

end JabinWang
