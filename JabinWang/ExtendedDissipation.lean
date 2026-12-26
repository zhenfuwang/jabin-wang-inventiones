import JabinWang.DensityKL
import JabinWang.ExtendedFisher
import JabinWang.KernelSolution
import JabinWang.ParticleVersion

/-!
# Inequality (8) with extended entropy and Fisher information

The left side takes values in the extended nonnegative reals. The
subtractions on the right use the extended reals to keep both signs
of the divergence terms. Finite initial entropy and positive diffusion
force finiteness of both terms on the left at every good time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

private theorem finite_dissipation_iff {A I B : ℝ≥0∞} {σ : ℝ} (hσ : 0 < σ) (hB : B ≠ ∞)
    (u v : ℝ) :
    ((↑(A + ENNReal.ofReal σ * I) : EReal) ≤ (B : EReal) - u - v) ↔
      A ≠ ∞ ∧ I ≠ ∞ ∧ A.toReal + σ * I.toReal ≤ B.toReal - u - v := by
  have hσ' := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hf : A + ENNReal.ofReal σ * I ≠ ∞ ↔ A ≠ ∞ ∧ I ≠ ∞ := by
    simp [Ne, ENNReal.mul_eq_top, hσ']
  rw [← EReal.coe_ennreal_toReal hB, ← EReal.coe_sub, ← EReal.coe_sub]
  by_cases h : A + ENNReal.ofReal σ * I ≠ ∞
  · obtain ⟨ha, hi⟩ := hf.mp h
    rw [← EReal.coe_ennreal_toReal h, EReal.coe_le_coe_iff,
      ENNReal.toReal_add ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.le, and_iff_right ha, and_iff_right hi]
  · rw [not_ne_iff.mp h]
    simp only [EReal.coe_ennreal_top, top_le_iff, EReal.coe_ne_top, false_iff]
    exact fun he => h (hf.mpr ⟨he.1, he.2.1⟩)

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {σN t s : ℝ}

/-- Definition 2, inequality (8) at time s. -/
def ExtendedDissipation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN s : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  (↑(absoluteKL m (ρ s) + ENNReal.ofReal σN * totalFisher ρ w s) : EReal) ≤
    (absoluteKL m (ρ 0) : EReal) -
      (∫ z, liftSum N (fun _ => f) z ∂particleLaw m ρ s) -
      kernelParticleDivergence (particleLaw m ρ s) κ

theorem ProbabilityData.nonneg_prefix (h : ProbabilityData ρ t) (hs : s ≤ t) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d), 0 ≤ ρ z.1 z.2 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const h.measurable)).mpr ?_
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right hs)) (h.probability.mono fun _ hu => hu.1)

/-- No finiteness assumption on the entropy at s or the cumulative
Fisher integral is needed. Both follow from (8). -/
theorem extendedDissipation_iff (hσ : 0 < σN) (h : ProbabilityData ρ t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hs : s ≤ t) (hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ s x)
    (hm : (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hw : ∀ i, AEStronglyMeasurable (w i)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))) :
    ExtendedDissipation ρ w f κ σN s ↔
      Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d) ∧
      FisherData ρ w s ∧ KernelDissipation ρ w f κ σN s := by
  have hh := h.nonneg_prefix hs
  have ha := absoluteKL_formula hp hm
  dsimp only [ExtendedDissipation, KernelDissipation, logPairing]
  rw [finite_dissipation_iff hσ h0, ha.1, ha.2, (absoluteKL_formula h.initial.1 h.initial.2).2,
    totalFisher_finite_iff h.measurable hh hw]
  exact and_congr_right fun _ => and_congr_right fun hf => by
    rw [hf.totalFisher_toReal h.measurable hh]

theorem extendedDissipation_of_infinite
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) = ∞) :
    ExtendedDissipation ρ w f κ σN s := by
  simp [ExtendedDissipation, h0]

end JabinWang
