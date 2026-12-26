import JabinWang.ExtendedDissipation
import JabinWang.WeakDefinition2

/-!
# Definition 2 with extended integrals

Only the weak equations, the probability data, a measurable weak
gradient and (8) enter the definition. Finiteness of the initial
entropy suffices to deduce the finite-integral formulation.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (6) and inequality (8), allowing infinite entropy and
Fisher information. The gradient is measured on the same intervals
as its Fisher integral. -/
structure ExtendedEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop extends ProbabilityData ρ t where
  gradient : DistributionGradient ρ w e t
  measurableGradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, AEStronglyMeasurable (w i)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  current : InteriorCurrent ρ F e t
  equation : InteriorParticleEquation ρ e F κ σN t
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), ExtendedDissipation ρ w f κ σN s

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σN t : ℝ}

theorem ExtendedEntropySolution.finite (h : ExtendedEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σN) (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    WeakEntropySolution ρ w e F f κ σN t := by
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d) ∧
      FisherData ρ w s ∧ KernelDissipation ρ w f κ σN s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.probability, h.measurableGradient,
      h.dissipation] with s hs hp hw hd
    exact (extendedDissipation_iff hσ h.toProbabilityData h0 hs.2 hp.1 hp.2 hw).mp hd
  exact ⟨h.toProbabilityData, (absoluteKL_formula h.initial.1 h.initial.2).1.mp h0,
    ha.mono fun _ hs => hs.1, h.gradient, ha.mono fun _ hs => hs.2.1, h.current, h.equation,
    ha.mono fun _ hs => hs.2.2⟩

theorem WeakEntropySolution.finite_initial (h : WeakEntropySolution ρ w e F f κ σN t) :
    absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ :=
  (absoluteKL_formula h.initial.1 h.initial.2).1.mpr h.initialEntropy

theorem WeakEntropySolution.extended (h : WeakEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σN) : ExtendedEntropySolution ρ w e F f κ σN t := by
  refine ⟨h.toProbabilityData, h.gradient, h.fisher.mono fun _ hs => hs.measurable,
    h.current, h.equation, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.probability, h.entropy, h.fisher,
    h.dissipation] with s hs hp he hw hd
  exact (extendedDissipation_iff hσ h.toProbabilityData h.finite_initial hs.2 hp.1 hp.2
    hw.measurable).mpr ⟨he, hw, hd⟩

theorem extendedEntropySolution_finite_iff (hσ : 0 < σN) :
    ExtendedEntropySolution ρ w e F f κ σN t ∧
      absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞ ↔
    WeakEntropySolution ρ w e F f κ σN t :=
  ⟨fun h => h.1.finite hσ h.2, fun h => ⟨h.extended hσ, h.finite_initial⟩⟩

/-- The extended inequality is also invariant under a change on null
sets, including when the initial entropy is infinite. -/
theorem ExtendedEntropySolution.congr (h : ExtendedEntropySolution ρ w e F f κ σN t)
    (ht : 0 ≤ t) (hσ : 0 < σN) (hv : ParticleVersion ρ q t) :
    ExtendedEntropySolution q w e F f κ σN t := by
  by_cases h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞
  · exact ((h.finite hσ h0).congr ht hv).extended hσ
  · have he : absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) = ∞ :=
      (densityKL_congr hv.initial.symm (ae_eq_refl _)).trans (not_ne_iff.mp h0)
    exact ⟨h.toProbabilityData.congr hv, h.gradient.congr hv, h.measurableGradient,
      hv.current h.current, hv.equation ht h.equation,
      ae_of_all _ fun _ => extendedDissipation_of_infinite he⟩

end JabinWang
