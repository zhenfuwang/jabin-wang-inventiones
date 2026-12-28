import JabinWang.MomentCluster
import JabinWang.MomentCurrent

/-!
# Simultaneous moment estimates for initial laws and particle representatives
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped ENNReal Topology

variable {N d : ℕ} {T δ : ℝ} {p q : Config N d → ℝ}
  {ρ r : ℝ → Config N d → ℝ}

/-- Quantitative control of spatial observables on the entire time slab.
The same positive constant works for all backgrounds, observables and
labels. The initial density need only be specified up to null sets. -/
structure ShiftedControl (p : Config N d → ℝ) (ρ : ℝ → Config N d → ℝ) (T δ : ℝ) : Prop where
  positive : 0 < δ
  estimate : ∀ {R C : ℝ} {k : Cell d → ℝ}, 1 ≤ R → 0 < C → FormBound k C → Measurable k →
    ∀ i : Fin N, Integrable (fun z => k (z.2 i)) (particleLaw (base N d) ρ T) ∧
      (∫ z, |k (z.2 i)| ∂particleLaw (base N d) ρ T) ≤
        R * T * (∫ x, |k x| ∂torusVolume d) +
          C * ((∫ x, shiftEntropy R (p x) ∂base N d) / δ)

theorem ShiftedControl.congr (h : ShiftedControl p ρ T δ) (he : p =ᵐ[base N d] q)
    (hl : particleLaw (base N d) ρ T = particleLaw (base N d) r T) :
    ShiftedControl q r T δ := by
  refine ⟨h.positive,?_⟩
  intro R C k hR hC hk hm i
  have hh : (∫ x, shiftEntropy R (p x) ∂base N d) =
      ∫ x, shiftEntropy R (q x) ∂base N d :=
    integral_congr_ae (he.mono fun _ hx => congrArg (shiftEntropy R) hx)
  rw [← hl,← hh]
  exact h.estimate hR hC hk hm i

namespace Existence

variable {P : Initial N d} {v : Population N d T}

theorem MomentControl.shifted (h : MomentControl P δ v) (hT : 0 ≤ T) (hδ : 0 < δ) :
    ShiftedControl P.p (density P v) T δ := by
  refine ⟨hδ,?_⟩
  intro R C k hR hC hk hm i
  rw [density_law]
  exact h.estimate hδ hT hR hC hk hm i

theorem PopulationLimit.moment_control {ι : Type*} {L : Ultrafilter ι}
    {u : ι → Population N d T} (hl : PopulationLimit L u v)
    (h : ∀ i, MomentControl P δ (u i)) : MomentControl P δ v :=
  fun m => le_of_tendsto (hl _ (m.observable P δ T)) (Eventually.of_forall fun i => h i m)

end Existence

end JabinWang
