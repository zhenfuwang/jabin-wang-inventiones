import JabinWang.Theorem1Particle
import JabinWang.ConfigurationTime
import JabinWang.InteriorTime

/-!
# Definition 2 with compactly supported time tests

The external current acts on tests supported strictly before the terminal
time. The bounds of the two potentials and the Fisher integral imply local
integrability of the entire drift pairing. No time norm of the singular
interaction is part of the definition.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finiteness of the regular current in the distributional pairing.
The time cutoff can meet the initial time. -/
def InteriorCurrent (ρ : ℝ → (Fin N → Cell d) → ℝ) (F : Cell d → E)
    (e : Fin d → E) (t : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ → ∀ η, EarlyTest t η →
    Integrable (fun z : ℝ × (Fin N → Cell d) => ρ z.1 z.2 *
      ((∑ i, ⟪F (z.2 i), (configurationTest e φ).grad i z⟫) * η z.1))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi fun _ => torusVolume d))

/-- Equation (6) in distributions with the initial pairing. Only smooth
time factors compactly supported in the open half-line below t are used. -/
def InteriorParticleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d) (σN t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  ∀ φ, MovingConfiguration φ →
    InteriorBalance (fun s => ∫ x, ρ s x * φ (s, x) ∂m)
      (fun s => (∫ x, ρ s x * deriv (fun q => φ (q, x)) s ∂m) +
        kernelConfiguration ρ e F κ (fun x => φ (s, x)) s +
        σN * (∫ x, ρ s x * jointLaplacian (fun y => φ (s, y)) x ∂m)) t

/-- The entropy solution with the local distributional interpretation
of equation (6) and the same almost everywhere inequality (8). -/
structure InteriorEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  initial : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => torusVolume d)
  entropy : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s
  fisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s
  current : InteriorCurrent ρ F e t
  equation : InteriorParticleEquation ρ e F κ σN t
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    logPairing m (ρ s) (ρ s) + σN * (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2
      ∂(volume.restrict (Ioc 0 s)).prod m) ≤
    logPairing m (ρ 0) (ρ 0) - (∫ z, liftSum N (fun _ => f) z ∂particleLaw m ρ s) -
      kernelParticleDivergence (particleLaw m ρ s) κ

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {σN t u K : ℝ} {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}

theorem SpaceTimeEntropySolution.interior (h : SpaceTimeEntropySolution ρ w e F f κ σN t) :
    InteriorEntropySolution ρ w e F f κ σN t :=
  ⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.gradient, h.fisher,
    fun φ hφ η hη => h.current φ hφ η hη.smooth hη.terminal,
    fun φ hφ η hη => (h.equation φ hφ.smooth hφ.periodic).2 η hη.smooth hη.terminal,
    h.dissipation⟩

theorem InteriorCurrent.restrict (h : InteriorCurrent ρ F e t) (hu : 0 ≤ u) (hut : u < t) :
    ExternalCurrent ρ F e u := by
  obtain ⟨χ, hχ, he⟩ := early_cutoff hu hut
  intro φ hφ η hη _
  have hi := h φ hφ _ (hχ.mul hη)
  rw [Measure.restrict_prod_eq_prod_univ] at hi ⊢
  refine (hi.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Ioc_subset_Ioc_right hut.le) (Subset.refl _)) le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  simp only [(he z.1 (Ioc_subset_Icc_self hz.1)).eq_of_nhds, Pi.one_apply, one_mul]

theorem InteriorEntropySolution.data (h : InteriorEntropySolution ρ w e F f κ σN t)
    (hu : 0 ≤ u) (hut : u < t) : KernelEntropyData ρ w e F f κ σN u := by
  have hs : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hut.le
  exact ⟨h.measurable, h.nonneg, fun s hst => h.mass s (hs hst), h.initial,
    ae_restrict_of_ae_restrict_of_subset hs h.entropy,
    ae_restrict_of_ae_restrict_of_subset hs h.gradient,
    ae_restrict_of_ae_restrict_of_subset hs h.fisher, h.current.restrict hu hut,
    ae_restrict_of_ae_restrict_of_subset hs h.dissipation⟩

/-- Recover integrability of every scalar drift on a shorter interval.
One good time strictly past the interval suffices for all smooth tests. -/
theorem KernelEntropyData.drift_local (h : KernelEntropyData ρ w e F f κ σN t)
    (hu : 0 ≤ u) (hut : u < t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F)
    {φ} (hφ : MovingConfiguration (N := N) (d := d) φ) :
    IntervalIntegrable (fun s => kernelConfiguration ρ e F κ (fun x => φ (s, x)) s)
      volume 0 u := by
  have hf := fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient
  have hi := h.current.integrable_field h.measurable h.nonneg hF hn
  obtain ⟨a, ha, haut⟩ := (Measure.dense_of_ae
    (ae_imp_of_ae_restrict (hf.and hi))).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hut)
  have ha0 : 0 ≤ a := hu.trans haut.1.le
  have hsub : Icc 0 a ⊆ Icc 0 t := Icc_subset_Icc_right haut.2.le
  obtain ⟨hfa, hia⟩ := ha ⟨ha0, haut.2.le⟩
  have hb := hφ.drift ha0 h.measurable h.nonneg (fun s hs => h.mass s (hsub hs)) he hk hia
    (hfa.score h.measurable h.nonneg).1
  have heq := hk.particle_equations (F := F) h.measurable h.nonneg h.mass he h.fisher h.gradient
  have hu' : uIcc 0 u ⊆ uIcc 0 a := by
    rw [uIcc_of_le hu, uIcc_of_le ha0]
    exact Icc_subset_Icc_right haut.1.le
  refine (hb.mono_set hu').congr_ae ?_
  rw [uIoc_of_le hu, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hut.le) heq]
    with s hs
  exact (hs.1 _ (hφ.slice s)).symm

/-- On every strictly shorter interval the compactly supported tests give
the full equation and the same dissipation hypothesis. -/
theorem InteriorEntropySolution.restrict (h : InteriorEntropySolution ρ w e F f κ σN t)
    (hu : 0 ≤ u) (hut : u < t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F) :
    SpaceTimeEntropySolution ρ w e F f κ σN u := by
  obtain ⟨a, hua, hat⟩ := exists_between hut
  have hb := h.data hu hut
  refine ⟨hb, ?_⟩
  intro φ hφ hp p b g
  have htest : MovingConfiguration φ := ⟨hφ, hp⟩
  have hi : IntervalIntegrable b volume 0 u :=
    (h.data (hu.trans hua.le) hat).drift_local hu hua he hn hk hF htest
  haveI := particleLaw_finite hb.measurable hb.nonneg hb.mass
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hc {ψ : ℝ × (Fin N → Cell d) → ℝ} (hψ : Continuous ψ) :=
    (particleLaw_integral (m := m) hu h.measurable h.nonneg (continuous_particle_integrable hψ)).2
  have hg : IntervalIntegrable g volume 0 u :=
    ((hc htest.time).add hi).add ((hc htest.laplacian).const_mul σN)
  exact ⟨hi, fun _ hη hend => (h.equation _ htest).extend hu hut.le (hc hφ.continuous) hg hη hend⟩

end JabinWang
