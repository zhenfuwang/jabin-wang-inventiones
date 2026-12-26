import JabinWang.Theorem1Slab

/-!
# Changing the Sobolev representative in the particle equations

The reference law used in the coefficients is unchanged at almost every
time. For a divergence pairing the null set must be removed under the
unweighted product measure, even where the particle density vanishes.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same approximating gradients and scalar actions work after an
almost-everywhere change in the potential. -/
theorem WeakDivergencePairing.congr {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {v w g₀ : Fin N → Ω → E} {D : ℝ} (h : WeakDivergencePairing m v g₀ D)
    (he : ∀ i, v i =ᵐ[m] w i) : WeakDivergencePairing m w g₀ D := by
  obtain ⟨hm, ⟨B, hb⟩, hi, g, A, hg, hc, ha, hl⟩ := h
  refine ⟨fun i => (hm i).congr (he i), ⟨B, fun i => ?_⟩, hi, g, A, hg, hc, ?_, hl⟩
  · filter_upwards [hb i, he i] with x hx heq
    rwa [← heq]
  · intro n
    rw [ha n]
    congr 1
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [he i] with x heq
    rw [heq]

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r r' : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P P' : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t σN : ℝ}

private theorem referenceLaw_on_interval {s : ℝ} (hs : s ∈ Icc 0 t)
    (hr : ∀ᵐ q ∂volume.restrict (Icc 0 t), r' q =ᵐ[volume] r q) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d)),
      referenceLaw (torusVolume d) r' z.1 = referenceLaw (torusVolume d) r z.1 := by
  have hsub : Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  have hlaw : ∀ᵐ q ∂volume.restrict (Ioc 0 s),
      referenceLaw (torusVolume d) r' q = referenceLaw (torusVolume d) r q := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hr] with q hq
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_of_ae hq] with x hx
    exact congrArg ENNReal.ofReal hx
  exact Measure.quasiMeasurePreserving_fst.ae hlaw

private theorem empiricalPotential_eq (e : Fin d → E) (hU : ∀ s, (P' s).U = (P s).U) :
    empiricalPotential (N := N) e P' = empiricalPotential e P := by
  funext i z
  simp only [empiricalPotential, hU]

private theorem drift_eq (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (u : Fin N → ℝ × (Fin N → Cell d) → E)
    (R : ReferenceEquation (Cell d) E) (T : LiouvilleTests (Cell d) E N d)
    {s : ℝ} (hs : s ∈ Icc 0 t)
    (hr : ∀ᵐ q ∂volume.restrict (Icc 0 t), r' q =ᵐ[volume] r q)
    (hU : ∀ s, (P' s).U = (P s).U) (hV : ∀ s, (P' s).V = (P s).V)
    (φ : TestData (Fin N → Cell d) E N) :
    particleDrift (torusVolume d) ρ r' P' e u R T s φ =
      particleDrift (torusVolume d) ρ r P e u R T s φ := by
  have he : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s,
      referenceLaw (torusVolume d) r' z.1 = referenceLaw (torusVolume d) r z.1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (referenceLaw_on_interval hs hr)
  unfold particleDrift liouvilleDrift
  apply congrArg (_ + ·)
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [he] with z hz
    simp only [vectorCorrection, Pi.sub_apply, empiricalPotential, meanPotential, hU, hz]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [he] with z hz
    simp only [matrixFluctuation, hV, hz]

/-- The additive weak tests and the dissipation inequality hold with the
new representative and unchanged vector and matrix kernels. -/
theorem EntropySolutionOnTests.changeReference
    (h : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 t), r' s =ᵐ[volume] r s)
    (hU : ∀ s, (P' s).U = (P s).U) (hV : ∀ s, (P' s).V = (P s).V) :
    EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r' P' e u R (torusTests N e)) R.divF δ := by
  refine ⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.particle, ?_,
    h.gradient, h.dissipation⟩
  intro φ hφ
  obtain ⟨hp, w, hw, ha, htest⟩ := h.weak φ hφ
  refine ⟨hp, w, hw, ?_, htest⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, ha] with s hs hA
  dsimp only
  rw [drift_eq ρ e u R _ hs hr hU hV]
  exact hA

/-- The integrated kernel actions are invariant on every initial
subinterval, including when its right endpoint is an exceptional time. -/
theorem KernelActions.changeReference {s : ℝ} {δ' : ℝ}
    (h : KernelActions (torusVolume d) ρ r u e P R s δ') (hs : s ∈ Icc 0 t)
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 t), r' s =ᵐ[volume] r s)
    (hU : ∀ s, (P' s).U = (P s).U) (hV : ∀ s, (P' s).V = (P s).V) :
    KernelActions (torusVolume d) ρ r' u e P' R s δ' := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := (volume.restrict (Ioc 0 s)).prod m
  have hm (i : Fin N) :
      meanPotential (torusVolume d) r P e i =ᵐ[μ] meanPotential (torusVolume d) r' P' e i := by
    filter_upwards [referenceLaw_on_interval (N := N) hs hr] with z hz
    simp only [meanPotential, hU, hz]
  have hac : particleLaw m ρ s ≪ μ := withDensity_absolutelyContinuous _ _
  have hemp := empiricalPotential_eq (N := N) e hU
  refine ⟨hemp.symm ▸ h.empirical, fun i => MemLp.ae_eq (hac.ae_le (hm i)) (h.mean i),
    h.drift, ?_, h.external, h.convolution, hemp.symm ▸ h.empirical_div,
    WeakDivergencePairing.congr h.mean_div hm⟩
  intro i k
  refine (h.matrix i k).congr (hac.ae_le ?_)
  filter_upwards [referenceLaw_on_interval (N := N) hs hr] with z hz
  simp only [matrixFluctuation, hV, hz]

end JabinWang
