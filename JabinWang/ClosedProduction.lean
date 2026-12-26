import JabinWang.FisherEndpoint

/-!
# Entropy production up to the final time

Finite Fisher information on the full interval gives the pair limits
at every endpoint. The external and interaction divergences and the
Fisher integral are continuous as functions of the endpoint. No global
integrability of the external current against the particle law is used.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal RealInnerProductSpace

theorem continuousOn_particleLaw_integral {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    [SigmaFinite m] {p : ℝ → Y → ℝ} {g : ℝ × Y → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hm : Measurable (Function.uncurry p)) (hp : ∀ s x, 0 ≤ p s x)
    (hi : Integrable g (particleLaw m p t)) :
    ContinuousOn (fun s => ∫ z, g z ∂particleLaw m p s) (Icc 0 t) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (particleLaw_integral ht hm hp hi).2 left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  exact hc.congr fun s hs =>
    (particleLaw_integral hs.1 hm hp (hi.mono_measure (particleLaw_mono m p hs.2))).1

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {K t s σN : ℝ}

theorem ParticleTestingData.coordinates (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t) (hf : FisherData ρ w s) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    (∀ i, MemLp (densityScore ρ w i) 2 μ) ∧
    ∀ i l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
      (fun z => ⟪densityScore ρ w i z, e j⟫) := by
  intro μ
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg
    (fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq))
  have hu := ((hf.gradient hs h.measurable h.nonneg h.mass he h.gradient).score
    h.measurable h.nonneg).1
  have hj := jointScore_particleSlice h.measurable h.nonneg
    (fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient) h.gradient
  exact ⟨hu, fun i l hil j => relativeCoordinate_time h.measurable h.nonneg hs
    (integrable_const _) (((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j))
    (hj.mono fun _ hq => hq.relative i l hil j)⟩

/-- The pair limits require no cutoff in time once Fisher information
is known to be finite through the endpoint. -/
theorem ParticleTestingData.limitsAt (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hs : s ∈ Icc 0 t)
    (hf : FisherData ρ w s) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    (∀ φ, MovingConfiguration φ → PairLimits μ κ e (movingTest e φ)) ∧
      DivergenceLimits μ κ := by
  intro μ
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg
    (fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq))
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleLaw ρ s i l hil
  obtain ⟨hu, hr⟩ := h.coordinates he hs hf
  exact ⟨fun _ hφ => (hφ.relative he h.measurable h.nonneg h.mass h.fisher h.gradient hs hu).limits
    hk ha, hk.divergenceLimits ha hu hr⟩

/-- The right side of (8) after moving the diffusion to the right. -/
noncomputable def entropyCeiling (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (σN s : ℝ) : ℝ :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m ρ s
  logPairing m (ρ 0) (ρ 0) - (∫ z, liftSum N (fun _ => f) z ∂μ) -
    kernelParticleDivergence μ κ - σN * scoreEnergy μ (densityScore ρ w)

theorem kernelDissipation_iff_ceiling (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ u x, 0 ≤ ρ u x) :
    KernelDissipation ρ w f κ σN s ↔ logPairing (Measure.pi fun _ => torusVolume d) (ρ s) (ρ s) ≤
      entropyCeiling ρ w f κ σN s := by
  dsimp only [KernelDissipation, entropyCeiling]
  rw [scoreEnergy_densityScore hm hp, ← le_sub_iff_add_le]

theorem ParticleTestingData.continuousOn_ceiling (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hF : BoundedDivergence F f e) (hf : FisherData ρ w t) (σN : ℝ) :
    ContinuousOn (entropyCeiling ρ w f κ σN) (Icc 0 t) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m ρ
  let b := empiricalPotential (N := N) e (kernelFields 0 U 0 0)
  let u := densityScore ρ w
  haveI : IsFiniteMeasure (particleLaw m ρ t) := particleLaw_finite h.measurable h.nonneg h.mass
  have hμ := fun {g} (hi : Integrable g (particleLaw m ρ t)) =>
    continuousOn_particleLaw_integral ht h.measurable h.nonneg hi
  have hu : ∀ i, MemLp (u i) 2 (μ t) := (h.coordinates he (right_mem_Icc.mpr ht) hf).1
  have hv : ∀ i, MemLp (b i) 2 (μ t) := hk.empirical_mem e
  have hext := hμ (hF.integrable_sum (ρ := ρ) (right_mem_Icc.mpr ht)).1
  have henergy : ContinuousOn (fun s => scoreEnergy (μ s) u) (Icc 0 t) :=
    continuousOn_finset_sum _ fun i _ => hμ ((hu i).integrable_norm_pow (p := 2) (by decide))
  have hcross : ContinuousOn (fun s => scoreCross (μ s) u b) (Icc 0 t) :=
    continuousOn_finset_sum _ fun i _ => hμ (integrable_score_inner (hu i) (hv i))
  have hd : ContinuousOn (fun s => kernelParticleDivergence (μ s) κ) (Icc 0 t) := by
    refine hcross.neg.congr fun s hs => ?_
    haveI : IsFiniteMeasure (μ s) := particleLaw_finite h.measurable h.nonneg
      (fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq))
    obtain ⟨hu', hr⟩ := h.coordinates he hs (hf.restrict hs.2)
    exact hk.divergence_eq (fun i l hil => relative_ae_particleLaw ρ s i l hil) hu' hr
  exact ((continuousOn_const.sub hext).sub hd).sub (continuousOn_const.mul henergy)

end JabinWang
