import JabinWang.SampledClipping
import JabinWang.Theorem4Borel

/-!
# The minimum moment rate among equivalent kernels
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace SampledRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ ψ : X → X → ℝ}

/-- Replace the pointwise envelope by the essential row supremum together
with the diagonal. The rate is intrinsic to the two sampling laws. -/
noncomputable def rate (μ : Measure X) (φ : X → X → ℝ) : ℝ≥0∞ :=
  ⨆ p : Ici (1 : ℝ), eLpNorm (size μ φ) (ENNReal.ofReal p.val) μ / ENNReal.ofReal p.val

noncomputable def gamma (μ : Measure X) (φ : X → X → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1600 ^ 2 + 36 * Real.exp 1 ^ 4) * rate μ φ ^ 2

theorem Agreement.rate_eq (h : Agreement μ φ ψ) : rate μ φ = rate μ ψ := by
  unfold rate
  exact iSup_congr fun _ => congrArg (· / _) (eLpNorm_congr_ae h.size_eq)

theorem Agreement.lower (h : Agreement μ φ ψ) : rate μ φ ≤ BorelRows.rate μ ψ := by
  rw [h.rate_eq]
  unfold rate BorelRows.rate
  refine iSup_mono fun p => ENNReal.div_le_div_right (eLpNorm_mono_enorm_ae ?_) _
  exact ae_of_all μ fun x => by
    rw [enorm_eq_self, enorm_eq_self]
    exact size_le μ ψ x

theorem gamma_le (μ : Measure X) [IsProbabilityMeasure μ] (φ : X → X → ℝ) :
    gamma μ φ ≤ BorelRows.gamma μ φ := by
  have h : Agreement μ φ φ := ⟨EventuallyEq.rfl, ae_of_all _ fun _ => rfl⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le h.lower 2) bot_le

variable [StandardBorelSpace X]

/-- The minimum is attained by a jointly Borel kernel centered for every
fixed argument. Equality of the envelopes holds almost everywhere, so
the same version minimizes all moment orders simultaneously. -/
theorem minimum (hp : AEMeasurable (uncurry φ) (μ.prod μ))
    (hd : AEMeasurable (fun x => φ x x) μ) (hc : Centered μ φ) :
    ∃ ψ, Measurable (uncurry ψ) ∧ DoubleCentered μ ψ ∧ Agreement μ φ ψ ∧
      BorelRows.envelope ψ =ᵐ[μ] size μ φ ∧ BorelRows.rate μ ψ = rate μ φ ∧
      BorelRows.gamma μ ψ = gamma μ φ := by
  obtain ⟨u, hu, h₁⟩ := representative hp hd
  obtain ⟨v, hv, h₂, hvb⟩ := clip μ hu
  obtain ⟨ψ, hm, hψ, h₃, hψb⟩ := repair hv (hc.congr (h₁.trans h₂))
  have he := h₁.trans (h₂.trans h₃)
  have heq : BorelRows.envelope ψ =ᵐ[μ] size μ φ := by
    filter_upwards [h₁.size_eq, he.size_eq] with x hx hx'
    apply le_antisymm
    · rw [hx]
      exact iSup_le fun z => (hψb x z).trans (hvb x z)
    · rw [hx']
      exact size_le _ _ _
  have hr : BorelRows.rate μ ψ = rate μ φ := by
    unfold BorelRows.rate rate
    exact iSup_congr fun _ => congrArg (· / _) (eLpNorm_congr_ae heq)
  exact ⟨ψ, hm, hψ, he, heq, hr, by rw [BorelRows.gamma, hr, gamma]⟩

end SampledRows

end JabinWang
