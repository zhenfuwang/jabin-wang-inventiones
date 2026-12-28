import JabinWang.MomentTransfer
import JabinWang.Proposition1Existence

/-!
# Existence with one shifted estimate for all initial densities
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

namespace System

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) (P : Initial N d) {K : ℝ}

/-- Fix the moment coefficient before specifying the initial law. For
each choice of initial law the current estimates and all the entropy
and symmetry requirements hold for the same population. -/
theorem moment_solution (N : ℕ) (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Initial N d,
      ∃ v : Population N d T, L.Evolution P T v ∧ MomentControl P δ v ∧
        CompactEntropySolution (density P v) (L.vector v) L.e L.F L.f L.κ L.σ T ∧
        ShiftedControl P.p (density P v) T δ ∧
        (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) := by
  obtain ⟨K,hK⟩ := (L.production N T).envelope
  have hδ := shiftFactor_pos K T L.positive
  refine ⟨_,hδ,fun P => ?_⟩
  obtain ⟨v,V,hv,hm,hc,ha,_⟩ := L.moment_approach P hT hK
  have hs := ((L.conditional_balance P hT).domain.closed hc ha).2
  exact ⟨v,hv,hm,hv.solution,MomentControl.shifted hm hT hδ,fun hp => (hs hp).exchangeable P⟩

end System

end

end Existence

end JabinWang
