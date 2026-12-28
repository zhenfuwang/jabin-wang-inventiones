import JabinWang.ShearDecay
import JabinWang.ShearFourier
import JabinWang.DensityImage

/-!
# Identification of transverse marginals at almost every time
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

def site (i : Fin N) (p : State N m → ℝ) :=
  (lawOfDensity (base N m) p).map (observe i)

theorem face_mem (p : State N m → ℝ) (i : Fin N) :
    ∀ᵐ x ∂lawOfDensity (base N m) p, observe i x ∈ testCell m :=
  (withDensity_absolutelyContinuous _ _).ae_le ((observe_preserving m i).quasiMeasurePreserving.ae
    (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)))

theorem site_moment (hm : Measurable p) (hn : ∀ᵐ x ∂base N m, 0 ≤ p x)
    (i : Fin N) (hu : PeriodicTest u) :
    (∫ y, u y ∂site i p) = moment p i u := by
  rw [site,integral_map (observe i).continuous.measurable.aemeasurable
    hu.1.continuous.aestronglyMeasurable,density_integral hm hn]
  rfl

theorem site_unique {p' : State N m → ℝ} (hm : Measurable p) (hm' : Measurable p')
    (hn : ∀ᵐ x ∂base N m, 0 ≤ p x) (hn' : ∀ᵐ x ∂base N m, 0 ≤ p' x)
    (hp : (∫ x, p x ∂base N m) = 1) (hp' : (∫ x, p' x ∂base N m) = 1)
    (i : Fin N) (hc : ∀ n, moment p i (waveC n) = moment p' i (waveC n))
    (hs : ∀ n, moment p i (waveS n) = moment p' i (waveS n)) :
    site i p = site i p' := by
  haveI := lawOfDensity_probability hn hp
  haveI := lawOfDensity_probability hn' hp'
  refine map_eq_of_waves (observe i).continuous.measurable (observe i).continuous.measurable
    (face_mem p i) (face_mem p' i) (fun n => ?_) (fun n => ?_)
  · rw [density_integral hm hn,density_integral hm' hn']
    exact hc n
  rw [density_integral hm hn,density_integral hm' hn']
  exact hs n

/-- The part of (6) needed to identify transverse marginals. -/
structure Spectrum (ρ : ℝ → State N m → ℝ) (σ T : ℝ) : Prop extends ProbabilityData ρ T where
  decay : ∀ (u : Cell m → ℝ), PeriodicTest u → ∀ l : ℝ, (∀ y, lap u y = -l * u y) →
    ∀ i : Fin N, ∀ᵐ t ∂volume.restrict (Icc 0 T), moment (ρ t) i u =
      exp (-(σ*l) * t) * moment (ρ 0) i u

theorem spectrum (hT : 0 ≤ T) (he : Orthonormal ℝ e) (hk : Parallel κ)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g) κ σ T) :
    Spectrum ρ σ T :=
  ⟨hp,fun _ hu _ hl => decay hT he hk hp h hu hl⟩

namespace Spectrum

variable (h : Spectrum ρ σ T) (h' : Spectrum q σ T)

include h h'

theorem moments (hi : ∀ i, site i (ρ 0) = site i (q 0))
    (hu : PeriodicTest u) {l : ℝ} (hl : ∀ y, lap u y = -l * u y) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), moment (ρ t) i u = moment (q t) i u := by
  filter_upwards [h.decay _ hu l hl i,h'.decay _ hu l hl i] with t ht ht'
  rw [ht,ht',← site_moment h.measurable.of_uncurry_left h.initial.1 i hu,
    ← site_moment h'.measurable.of_uncurry_left h'.initial.1 i hu,hi]

theorem marginals (hi : ∀ i, site i (ρ 0) = site i (q 0)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i, site i (ρ t) = site i (q t) := by
  refine ae_all_iff.mpr fun i => ?_
  have hc := ae_all_iff.mpr fun n => h.moments h' hi (waveC_test n) (waveC_lap n) i
  have hs := ae_all_iff.mpr fun n => h.moments h' hi (waveS_test n) (waveS_lap n) i
  filter_upwards [hc,hs,h.probability,h'.probability] with t hc' hs' hp hq
  exact site_unique h.measurable.of_uncurry_left h'.measurable.of_uncurry_left
    hp.1 hq.1 hp.2 hq.2 i hc' hs'

end Spectrum

end

end Shear

end JabinWang
