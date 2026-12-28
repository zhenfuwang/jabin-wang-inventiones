import JabinWang.MomentBalance

/-!
# The enlarged convex feasibility problem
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

/-- The empty family recovers the original particle and entropy tests. -/
def withMoments (K : ℝ) (y : (Test N d T × TimeWeight T) × MomentBatch N d)
    (v : Population N d T) :=
  MomentBalance.constraints L P (L.residual P) K y v

theorem moment_balance (hT : 0 ≤ T) (hK : (L.production N T).Envelope K) :
    MomentBalance (T := T) L P (L.residual P) K :=
  ⟨L.conditional_balance P hT, L.residual_time P, fun W => W.feasible P L hT hK⟩

theorem moment_problem (hT : 0 ≤ T) (hK : (L.production N T).Envelope K) :
    Problem (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v))
      (L.withMoments (T := T) P K) :=
  (L.moment_balance P hT hK).problem

/-- Separation gives a *single* evolution satisfying the moment
inequalities for all choices of label, shift and bounded potential.
Keep the trial filter for a second compactness argument. -/
theorem moment_approach (hT : 0 ≤ T) (hK : (L.production N T).Envelope K) :
    ∃ (q : Population N d T) (V : Ultrafilter (Trial (region N d T) (Axis N d))),
      L.Evolution P T q ∧ MomentControl P (shiftFactor K T L.σ) q ∧
      Converges (region N d T) V Trial.toState q ∧
      (∀ᶠ u in (V : Filter (Trial (region N d T) (Axis N d))),
        Gradient u.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant u.toState)) ∧
      ∀ y w ε, 0 < ε → ∀ᶠ u in (V : Filter (Trial (region N d T) (Axis N d))),
        L.residual P y u.toState + (L.production N T).penalty P.S w u.toState ≤ ε := by
  obtain ⟨q,V,⟨h,he⟩,hr⟩ := (L.moment_balance P hT hK).approach
  exact ⟨q,V,⟨h.finite,h.gradient,he,h.mass,h.energy⟩,hr⟩

end System

end

end Existence

end JabinWang
