import JabinWang.CompactTime
import JabinWang.InteriorParticle
import JabinWang.MovingDrift

/-!
# The compactly supported particle drift

Choose a good time after the temporal support of a joint test. All
regularized integrals agree with the corresponding integrals on that
shorter interval. This gives both the existence of the distributional
pairings and the disintegration of the full drift.
-/

namespace JabinWang
open MeasureTheory Set Finset Filter
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {s t K : ℝ}
  {T : TestData (Fin N → Cell d) E N} {φ : ℝ × (Fin N → Cell d) → ℝ}

/-- Normalized particle data used only for disintegration. Neither
an evolution equation nor an entropy inequality is assumed here. -/
structure ParticleTestingData (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s
  fisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s
  current : InteriorCurrent ρ F e t

theorem ParticleTestingData.good_time (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hs : s ∈ Ioo 0 t) :
    ∃ u ∈ Ioo s t,
      let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ u
      (∀ i, MemLp (densityScore ρ w i) 2 μ) ∧ ∀ i : Fin N, Integrable (fun z => F (z.2 i)) μ := by
  obtain ⟨a, ha, hat⟩ := exists_between hs.2
  have hi := (h.current.restrict (hs.1.le.trans ha.le) hat).integrable_field
    h.measurable h.nonneg hF hn
  have hf := fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient
  have hf' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hat.le) hf
  obtain ⟨u, hu, hu'⟩ := (Measure.dense_of_ae
    (ae_imp_of_ae_restrict (hf'.and hi))).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ha)
  obtain ⟨hw, hF'⟩ := hu ⟨hs.1.le.trans hu'.1.le, hu'.2.le⟩
  exact ⟨u, ⟨hu'.1, hu'.2.trans hat⟩, (hw.score h.measurable h.nonneg).1, hF'⟩

theorem pairRow_extend (hst : s ≤ t) {b : ℝ × (Fin N → Cell d) → ℝ}
    (hb : ∀ z, s < z.1 → b z = 0) (i : Fin N) (k : Cell d → ℝ) :
    pairRow (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) i b k =
      pairRow (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) i b k := by
  unfold pairRow
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun l _ => (integral_particleLaw_extend hst ?_).symm)
  intro z hz
  simp [hb z hz]

theorem PairLimits.extend (hst : s ≤ t) (hz : ∀ i z, s < z.1 → T.grad i z = 0)
    (h : PairLimits (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) κ e T) :
    PairLimits (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) κ e T := by
  intro i j b
  have hb : ∀ z, s < z.1 → b z = 0 := fun z h => by simp [b, hz i z h]
  simp only [particleAction, pairRow_extend hst hb]
  exact h i j

theorem kernelParticleDrift_extend (hst : s ≤ t) (hz : ∀ i z, s < z.1 → T.grad i z = 0) :
    kernelParticleDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) F κ e T =
      kernelParticleDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) F κ e T := by
  refine sum_congr rfl fun i _ => congrArg₂ (· + ·)
    (integral_particleLaw_extend hst ?_).symm (sum_congr rfl fun j _ => ?_)
  · intro z h
    simp [hz i z h]
  · have hb : ∀ z, s < z.1 → ⟪T.grad i z, e j⟫ = 0 := fun z h => by simp [hz i z h]
    simp only [particleAction, pairRow_extend hst hb]

theorem movingTest_grad_zero {u : ℝ} (hz : ∀ x, φ (u, x) = 0) (i : Fin N) (x) :
    (movingTest e φ).grad i (u, x) = 0 := by
  simp [movingTest, configurationTest, hz]

theorem kernelConfiguration_zero (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) :
    kernelConfiguration ρ e F κ (fun _ => 0) s = 0 := by
  simp [kernelConfiguration, kernelParticleDrift, configurationTest, particleAction, pairRow]
  exact Or.inr (Or.inr tendsto_const_nhds.limUnder_eq)

theorem ParticleTestingData.compact_drift (h : ParticleTestingData ρ w e F t)
    (ht : 0 < t) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
    let B := fun q => kernelConfiguration ρ e F κ (fun x => φ (q, x)) q
    (∀ i : Fin N, Integrable (fun z => ⟪F (z.2 i), (movingTest e φ).grad i z⟫) μ) ∧
    PairLimits μ κ e (movingTest e φ) ∧ IntervalIntegrable B volume 0 t ∧
      kernelParticleDrift μ F κ e (movingTest e φ) = ∫ q in (0 : ℝ)..t, B q := by
  intro μ B
  obtain ⟨a, ha, hz⟩ := hc.cut ht
  obtain ⟨u, hu, hw, hi⟩ := h.good_time he hn hF ha
  have hu' : u ∈ Icc 0 t := ⟨ha.1.le.trans hu.1.le, hu.2.le⟩
  have hg : ∀ i z, u < z.1 → (movingTest e φ).grad i z = 0 :=
    fun i z hq => movingTest_grad_zero (hz z.1 (hu.1.trans hq)) i z.2
  have hb : ∀ q, u < q → B q = 0 := by
    intro q hq
    unfold B
    rw [funext (hz q (hu.1.trans hq)), kernelConfiguration_zero]
  obtain ⟨hl, hB, heq⟩ := hφ.drift_time he h.measurable h.nonneg h.mass h.fisher h.gradient
    hk hu' hi hw
  refine ⟨fun i => integrable_particleLaw_extend hu'.2 ?_
    (integrable_inner_of_top (hi i) (hφ.grad_top e i)), hl.extend hu'.2 hg,
    integrable_time_extend hu'.1 hu'.2 hb hB, ?_⟩
  · intro z hq
    simp [hg i z hq]
  · exact (kernelParticleDrift_extend hu'.2 hg).trans
      (heq.trans (integral_time_extend hu'.1 hu'.2 hb))

end JabinWang
