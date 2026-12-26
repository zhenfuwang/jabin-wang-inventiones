import JabinWang.TimeSections

/-!
# Distributional time equation of the reference density

Testing the equation against a product of a spatial test and a temporal
test gives the time balance with the prescribed source. Fubini identifies
its scalar primitive with the pairing of the spatially resolved primitive.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ}

/-- The time derivative of the reference density is `g` in the sense of
tensor-product tests. Subtracting the initial pairing includes the trace
at zero, and the temporal test vanishes at the final time. -/
def ReferenceTimeEquation (f g : ℝ → Cell d → ℝ) (T : ℝ) : Prop :=
  ∀ ψ : Cell d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η T = 0 →
      (∫ s in (0 : ℝ)..T, ((∫ x, f s x * ψ x) - (∫ x, f 0 x * ψ x)) * deriv η s) =
        -(∫ s in (0 : ℝ)..T, (∫ x, g s x * ψ x) * η s)

/-- The distributional equation yields the time balance with the actual
source pairing as its scalar derivative. -/
theorem ReferenceTimeEquation.balance {f g : ℝ → Cell d → ℝ} {T : ℝ}
    (h : ReferenceTimeEquation f g T) (ht : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖f s x‖ ≤ C)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume)) :
    ReferenceTimeBalance f g T := by
  intro ψ hψ hc
  have hp := ReferenceTimeBalance.density_pairing hf hb hψ.continuous hc
  obtain ⟨hw, he⟩ := ReferenceTimeBalance.source_pairing ht.le hg hψ.continuous hc
  refine ⟨hp.intervalIntegrable_of_Icc ht.le, _, hw, ?_, h ψ hψ hc⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact he s hs

end JabinWang
