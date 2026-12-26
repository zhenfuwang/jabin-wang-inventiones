import JabinWang.FunctionEquation

/-!
# Definition 2 with ordinary Lebesgue integrals

The two signed terms in (8) are finite Lebesgue integrals. Entropy
and Fisher information are extended nonnegative integrals. With finite
initial entropy the ordinary inequality supplies exactly the Fisher
information needed to identify the regularized terms in (6) and (8).
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Absolute convergence of the individual divergence terms at time s. -/
def DivergenceIntegrable (ρ : ℝ → (Fin N → Cell d) → ℝ) (D : Cell d → ℝ) (s : ℝ) : Prop :=
  ∀ i, PairIntegrable (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) i (fun _ => 1) D

/-- Inequality (8) evaluated by ordinary pair integrals. -/
def FunctionDissipation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (f D : Cell d → ℝ) (σN s : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  (↑(absoluteKL m (ρ s) + ENNReal.ofReal σN * totalFisher ρ w s) : EReal) ≤
    (absoluteKL m (ρ 0) : EReal) -
      (∫ z, liftSum N (fun _ => f) z ∂particleLaw m ρ s) -
      functionDivergence (particleLaw m ρ s) D

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ} {κ : KernelDistribution d} {σN s t : ℝ}

theorem DivergenceIntegrable.restrict (h : DivergenceIntegrable ρ D t) (hs : s ≤ t) :
    DivergenceIntegrable ρ D s :=
  fun i l hil => (h i l hil).mono_measure (particleLaw_mono _ ρ hs)

theorem FunctionDissipation.fisher (hd : FunctionDissipation ρ w f D σN s)
    (hσ : 0 < σN) (h : ProbabilityData ρ t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hs : s ≤ t) (hw : ∀ i, AEStronglyMeasurable (w i)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))) :
    FisherData ρ w s := by
  apply (totalFisher_finite_iff h.measurable (h.nonneg_prefix hs) hw).mp
  intro hinf
  dsimp only [FunctionDissipation] at hd
  rw [← EReal.coe_ennreal_toReal h0, ← EReal.coe_sub, ← EReal.coe_sub, hinf,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ).ne', add_top, EReal.coe_ennreal_top,
    top_le_iff] at hd
  exact EReal.coe_ne_top _ hd

variable [InnerProductSpace ℝ E] {e : Fin d → E} {F : Cell d → E}

/-- Definition 2 where K and div K have integrable densities. The
equations and the integrability of their terms refer only to functions. -/
structure FunctionEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (σN t : ℝ) : Prop extends ProbabilityData ρ t where
  equation : FunctionParticleEquation ρ e F K σN t
  gradient : DistributionGradient ρ w e t
  measurableGradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, AEStronglyMeasurable (w i)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  integrable : ∀ᵐ s ∂volume.restrict (Icc 0 t), DivergenceIntegrable ρ D s
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), FunctionDissipation ρ w f D σN s

theorem FunctionEntropySolution.congr (h : FunctionEntropySolution ρ w e F f K D σN t)
    (hv : ParticleVersion ρ q t) : FunctionEntropySolution q w e F f K D σN t := by
  refine ⟨h.toProbabilityData.congr hv, h.equation.congr hv, h.gradient.congr hv,
    h.measurableGradient, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, h.integrable] with s hs hi
    unfold DivergenceIntegrable
    rw [← hv.law hs.2]
    exact hi
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hv.agree, h.dissipation] with s hs he hd
    dsimp only [FunctionDissipation, absoluteKL] at hd ⊢
    rw [densityKL_congr he (ae_eq_refl _), densityKL_congr hv.initial (ae_eq_refl _),
      hv.totalFisher hs.2, hv.law hs.2] at hd
    exact hd

theorem FunctionEntropySolution.integrable_before
    (h : FunctionEntropySolution ρ w e F f K D σN t) (hs : s ∈ Ico 0 t) :
    DivergenceIntegrable ρ D s := by
  obtain ⟨u, hu, hu'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict h.integrable)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hs.2)
  exact (hu ⟨hs.1.trans hu'.1.le, hu'.2.le⟩).restrict hu'.1.le

theorem PairTests.dissipation_iff (h : PairTests
    (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) e)
    (hd : NegSobolev (kernelDiv κ)) (hD : KernelDensity (kernelDiv κ) () D)
    (hi : DivergenceIntegrable ρ D s) :
    FunctionDissipation ρ w f D σN s ↔ ExtendedDissipation ρ w f κ σN s := by
  dsimp only [FunctionDissipation, ExtendedDissipation]
  rw [h.divergence hd hD hi]

theorem FunctionEntropySolution.compact (h : FunctionEntropySolution ρ w e F f K D σN t)
    (ht : 0 < t) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hK : ∀ j, KernelDensity κ j (K j)) (hD : KernelDensity (kernelDiv κ) () D)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    CompactEntropySolution ρ w e F f κ σN t := by
  have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.dissipation, h.measurableGradient]
      with s hs hh hw
    exact hh.fisher hσ h.toProbabilityData h0 hs.2 hw
  have heq := (functionParticle_iff_compact h.toProbabilityData ht he h.gradient hf hk hK).mp
    h.equation
  refine ⟨h.toProbabilityData, heq.2, h.gradient, h.measurableGradient, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hf, h.integrable, h.dissipation]
    with s hs hi hj hh
  have ha := h.toProbabilityData.pairTests he h.gradient hf hs hi
  exact (ha.dissipation_iff hd hD hj).mp hh

end JabinWang
