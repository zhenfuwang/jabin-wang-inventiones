import JabinWang.DivergenceBudget
import JabinWang.ClosedDissipation

/-!
# Proposition 1, inequality (9), for a given entropy solution

Retain the terminal entropy, absorb half the diffusion and keep the
norm of div K separate. All constants below use the Euclidean norm of
a vector potential. No reference equation is involved.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σ σN : ℝ}

noncomputable def productionRate (κ : KernelDistribution d) (f : Cell d → ℝ) (σ : ℝ) : ℝ :=
  frobeniusNegativeNorm (kernelDiv κ) ^ 2 / (2 * σ) + divergenceSize f

theorem productionRate_nonneg (κ : KernelDistribution d) (f : Cell d → ℝ) (hσ : 0 < σ) :
    0 ≤ productionRate κ f σ :=
  add_nonneg (by positivity) ENNReal.toReal_nonneg

theorem ParticleTestingData.production (h : ParticleTestingData ρ w e F t)
    (hs : s ∈ Icc 0 t) (hσ : 0 < σ) (hle : σ ≤ σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hf : FisherData ρ w s) (hdiss : KernelDissipation ρ w f κ σN s) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    logPairing m (ρ s) (ρ s) + σN / 2 * scoreEnergy (particleLaw m ρ s) (densityScore ρ w) ≤
      logPairing m (ρ 0) (ρ 0) + N * s * productionRate κ f σ := by
  intro m
  let μ := particleLaw m ρ s
  have hm := fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq)
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg hm
  have hmass : μ.real univ = s := by
    rw [measureReal_def, particleLaw_mass h.measurable h.nonneg hm, ENNReal.toReal_ofReal hs.1]
  obtain ⟨hu, hr⟩ := h.coordinates he hs hf
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleLaw ρ s i l hil
  have hb := kernelParticleDivergence_budget hσ he hk hd ha hu hr
  rw [hmass] at hb
  have hext := hF.external_cost h.measurable h.nonneg h.mass hs
  dsimp only [KernelDissipation] at hdiss
  rw [← scoreEnergy_densityScore h.measurable h.nonneg] at hdiss
  unfold productionRate
  linarith only [hdiss, hext, (neg_le_abs _).trans hb,
    mul_le_mul_of_nonneg_right hle (scoreEnergy_nonneg μ (densityScore ρ w))]

/-- The extended form of (9) does not assign zero to divergent integrals. -/
def EntropyFisherBound (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (κ : KernelDistribution d)
    (f : Cell d → ℝ) (σ σN s : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  absoluteKL m (ρ s) + ENNReal.ofReal (σN / 2) * totalFisher ρ w s ≤
    absoluteKL m (ρ 0) + ENNReal.ofReal (N * s * productionRate κ f σ)

theorem ParticleTestingData.energy (h : ParticleTestingData ρ w e F t)
    (hs : s ∈ Icc 0 t) (hσ : 0 < σ) (hle : σ ≤ σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hf : FisherData ρ w s) (hdiss : KernelDissipation ρ w f κ σN s)
    (hi : Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)) :
    EntropyFisherBound ρ w κ f σ σN s := by
  have hσN := hσ.trans_le hle
  have hn := (absoluteKL_formula (ae_of_all _ (h.nonneg s)) (h.mass s hs))
  have h0 := (absoluteKL_formula (ae_of_all _ (h.nonneg 0))
    (h.mass 0 (left_mem_Icc.mpr (hs.1.trans hs.2)))).2
  have hp : ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d),
      0 ≤ ρ z.1 z.2 := ae_of_all _ fun _ => h.nonneg _ _
  have hfi := (totalFisher_finite_iff h.measurable hp hf.measurable).mpr hf
  have hb := h.production hs hσ hle he hk hd hF hf hdiss
  dsimp only at hb
  rw [scoreEnergy_densityScore h.measurable h.nonneg,
    ← hf.totalFisher_toReal h.measurable hp] at hb
  unfold logPairing at hb
  rw [← hn.2, ← h0] at hb
  have hu := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_mul
    (half_pos hσN).le, ENNReal.ofReal_toReal (hn.1.mpr hi), ENNReal.ofReal_toReal hfi] at hu
  exact hu.trans (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le le_rfl))

/-- The same representative that satisfies (8) at all times satisfies
(9) at all times. This applies to every selection in Theorem 1. -/
theorem ClosedEntropySolution.energy (h : ClosedEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σ) (hle : σ ≤ σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hs : s ∈ Icc 0 t) : EntropyFisherBound ρ w κ f σ σN s := by
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) = ∞
  · simp [EntropyFisherBound, h0]
  have hp := h.testing (hσ.trans_le hle) he h0 h.nonneg h.mass
  have hu := h.finiteAt h0 s hs
  exact hp.energy hs hσ hle he hk hd hF hu.fisher hu.dissipation hu.entropy

theorem CompactEntropySolution.energy (h : CompactEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σ) (hle : σ ≤ σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), EntropyFisherBound ρ w κ f σ σN s := by
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) = ∞
  · exact ae_of_all _ fun s => by simp [EntropyFisherBound, h0]
  obtain ⟨q, hv, hpos, hm⟩ := h.toProbabilityData.version
  have hq := h.congr hv
  have hi : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) =
      absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) :=
    densityKL_congr hv.initial (ae_eq_refl _)
  have h0' := hi.symm.trans_ne h0
  have hσN := hσ.trans_le hle
  have hp := hq.testing hσN he h0' hpos (fun u _ => hm u)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hq.dissipation, hq.measurableGradient,
    hv.agree] with s hs hu hw heq
  obtain ⟨hent, hf, hdis⟩ := (extendedDissipation_iff hσN hq.toProbabilityData h0' hs.2
    (ae_of_all _ (hpos s)) (hm s) hw).mp hu
  have hs' : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s) =
      absoluteKL (Measure.pi fun _ => torusVolume d) (q s) :=
    densityKL_congr heq (ae_eq_refl _)
  dsimp only [EntropyFisherBound]
  rw [hi, hs', hv.totalFisher hs.2]
  exact hp.energy hs hσ hle he hk hd hF hf hdis hent

end JabinWang
