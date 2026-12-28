import JabinWang.ShearSpectrum
import JabinWang.CurrentEquation
import JabinWang.MarginalTransport

/-!
# The transverse occupation measure is independent of the shear and interaction
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {q : ℝ → State N m → ℝ}

def readSite (i : Fin N) (z : Slab N m) := observe i z.2

theorem readSite_continuous (m : ℕ) (i : Fin N) : Continuous (readSite (m := m) i) :=
  (observe i).continuous.comp continuous_snd

def visit (ρ : ℝ → State N m → ℝ) (s : ℝ) (i : Fin N) :=
  (particleLaw (base N m) ρ s).map (readSite i)

theorem site_congr {p' : State N m → ℝ} (h : p =ᵐ[base N m] p') (i : Fin N) :
    site i p = site i p' := by
  rw [site,site,lawOfDensity_congr h]

theorem visit_integrable (ρ : ℝ → State N m → ℝ) (s : ℝ) (i : Fin N) (hg : Measurable g) :
    Integrable g (visit ρ s i) ↔ Integrable (fun z => g (observe i z.2))
      (particleLaw (base N m) ρ s) :=
  integrable_map_measure hg.aestronglyMeasurable (readSite_continuous m i).measurable.aemeasurable

theorem visit_integral (ρ : ℝ → State N m → ℝ) (s : ℝ) (i : Fin N) (hg : Measurable g) :
    (∫ y, g y ∂visit ρ s i) =
      ∫ z, g (observe i z.2) ∂particleLaw (base N m) ρ s :=
  integral_map (readSite_continuous m i).measurable.aemeasurable hg.aestronglyMeasurable

theorem visit_current (ρ : ℝ → State N m → ℝ) (s : ℝ) (he : Orthonormal ℝ e)
    (hg : Measurable g) :
    ParticleCurrent ρ (field e g) s ↔ ∀ i, Integrable g (visit ρ s i) := by
  apply forall_congr'
  intro i
  rw [visit_integrable _ _ _ hg]
  have hf : StronglyMeasurable (fun z : Slab N m => field e g (z.2 i)) :=
    (hg.comp (readSite_continuous m i).measurable).stronglyMeasurable.smul stronglyMeasurable_const
  have hv : Measurable (fun z : Slab N m => g (observe i z.2)) :=
    hg.comp (readSite_continuous m i).measurable
  rw [← integrable_norm_iff hf.aestronglyMeasurable,← integrable_norm_iff hv.aestronglyMeasurable]
  simp only [norm_field he,observe_apply]

theorem visit_mem (ρ : ℝ → State N m → ℝ) (s : ℝ) (i : Fin N) :
    ∀ᵐ z ∂particleLaw (base N m) ρ s, readSite i z ∈ testCell m :=
  observe_ae ρ s i (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico))

theorem Spectrum.occupation_moment (h : Spectrum ρ σ T) (h' : Spectrum q σ T)
    (hi : ∀ i, site i (ρ 0) = site i (q 0)) (hs : s ∈ Icc 0 T)
    (hu : PeriodicTest u) {l : ℝ} (hl : ∀ y, lap u y = -l * u y) (i : Fin N) :
    (∫ z, u (readSite i z) ∂particleLaw (base N m) ρ s) =
      ∫ z, u (readSite i z) ∂particleLaw (base N m) q s := by
  haveI := h.toProbabilityData.spacetime_finite hs.2
  haveI := h'.toProbabilityData.spacetime_finite hs.2
  have hf : Continuous (fun z : Slab N m => u (readSite i z)) :=
    hu.1.continuous.comp (readSite_continuous m i)
  rw [(h.toProbabilityData.spacetime_integral hs (continuous_particle_integrable hf)).1,
      (h'.toProbabilityData.spacetime_integral hs (continuous_particle_integrable hf)).1]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hs.1,restrict_Ioc_eq_restrict_Icc]
  exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl)
    (h.moments h' hi hu hl i)

/-- Matching only the individual transverse marginals at time zero
suffices. No joint independence or exchangeability is needed. -/
theorem Spectrum.visits (h : Spectrum ρ σ T) (h' : Spectrum q σ T)
    (hi : ∀ i, site i (ρ 0) = site i (q 0)) (hs : s ∈ Icc 0 T) (i : Fin N) :
    visit ρ s i = visit q s i := by
  haveI := h.toProbabilityData.spacetime_finite hs.2
  haveI := h'.toProbabilityData.spacetime_finite hs.2
  have hf := (readSite_continuous m i).measurable
  exact map_eq_of_waves hf hf (visit_mem ρ s i) (visit_mem q s i)
    (fun n => h.occupation_moment h' hi hs (waveC_test n) (waveC_lap n) i)
    (fun n => h.occupation_moment h' hi hs (waveS_test n) (waveS_lap n) i)

end

end Shear

end JabinWang
