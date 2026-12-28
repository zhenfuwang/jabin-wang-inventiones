import JabinWang.SkewFeasibility
import JabinWang.ExistenceEnergy

/-!
# Mass recovery and construction of a particle evolution
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

/-- The skew correction only affects the weak balance. The same full
production functional controls both nonsymmetric and symmetric data. -/
structure Evolution (A : Potential d) (L : System d E) (P : Initial N d)
    (T : ℝ) (v : Population N d T) : Prop extends L.Estimates P T v where
  equation : ∀ u, A.residual L P u v = 0

theorem mass_ae (hT : 0 ≤ T) (h : ∀ u, A.residual L P u v = 0) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1 := by
  refine System.mass_of_time hT fun r hr ht => ?_
  rw [← A.residual_time L P hr ht]
  exact h _

namespace Potential

variable (A : Potential d) (L : System d E) (P : Initial N d)

theorem exists_symmetric_evolution (hT : 0 ≤ T) (hp : ExchangeableDensity (torusVolume d) P.p) :
    ∃ v : Population N d T, Evolution A L P T v ∧ ExchangeableOn (density P v) T := by
  obtain ⟨v,hf,⟨hg,hi⟩,hr,he⟩ := (A.symmetric_balance L P hT hp).exists_solution
  exact ⟨v, ⟨⟨hf,hg,mass_ae hT hr,he⟩,hr⟩, hi.exchangeable P⟩

theorem exists_evolution (hT : 0 ≤ T) :
    ∃ v : Population N d T, Evolution A L P T v ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) := by
  by_cases hp : ExchangeableDensity (torusVolume d) P.p
  · obtain ⟨v,hv,hi⟩ := A.exists_symmetric_evolution L P hT hp
    exact ⟨v,hv,fun _ => hi⟩
  obtain ⟨v,hf,hg,hr,he⟩ := (A.balance L P hT).exists_solution
  exact ⟨v,⟨⟨hf,hg,mass_ae hT hr,he⟩,hr⟩,fun h => (hp h).elim⟩

end Potential

end Skew

end

end JabinWang
