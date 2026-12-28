import JabinWang.ReferenceSobolevTimes
import JabinWang.CompactFlux

/-!
# Transporting arbitrary space-time tests to the selected reference
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {σ : ℝ}

/-- All terms use the same representative, including the velocity defined by
a distributional convolution. A change on null slices or on spatial null
sets leaves the individual test identity intact. -/
theorem FluxTestIdentity.congr (hT : 0 ≤ T) (h₀ : v 0 =ᵐ[volume] r 0)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 T), v u =ᵐ[volume] r u)
    {φ : ℝ × Cell d → ℝ} (heq : FluxTestIdentity κ F r e σ T φ) :
    FluxTestIdentity κ F v e σ T φ := by
  have he (t : ℝ) (ht : v t =ᵐ[volume] r t) :
      v t =ᵐ[torusVolume d] r t := ae_restrict_of_ae ht
  unfold FluxTestIdentity at heq ⊢
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (heq.trans (congrArg Neg.neg ?_))
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ha] with t ht
    exact integral_congr_ae ((he t ht).mul (ae_eq_refl _))
  · exact integral_congr_ae ((he 0 h₀).mul (ae_eq_refl _))
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ha] with t ht
    have hvel : torusVelocity κ F v e t = torusVelocity κ F r e t := by
      funext j x
      simp only [torusVelocity, kernelConvolution_congr κ ht]
    rw [hvel]
    symm
    unfold cellFluxAction
    refine Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) (integral_congr_ae ?_)
      (congrArg (σ * ·) (integral_congr_ae ?_))
    · filter_upwards [he t ht] with x hx
      rw [hx]
    · filter_upwards [he t ht] with x hx
      rw [hx]

namespace ReferenceVersion

theorem flux_test (h : ReferenceVersion r v T c) (hT : 0 ≤ T)
    {φ : ℝ × Cell d → ℝ} (heq : FluxTestIdentity κ F r e σ T φ) :
    FluxTestIdentity κ F v e σ T φ :=
  FluxTestIdentity.congr hT h.initial h.agree heq

theorem compact (h : ReferenceVersion r v T c) (hT : 0 ≤ T)
    (heq : CompactFluxEquation κ F r e σ T) : CompactFluxEquation κ F v e σ T :=
  fun φ hm hp ht => h.flux_test hT (heq φ hm hp ht)

theorem spaceTime (h : ReferenceVersion r v T c) (hT : 0 ≤ T)
    (heq : SpaceTimeFluxEquation κ F r e σ T) : SpaceTimeFluxEquation κ F v e σ T :=
  fun φ hm hp ht => h.flux_test hT (heq φ hm hp ht)

end ReferenceVersion

end JabinWang
