import JabinWang.MomentProblem
import JabinWang.MomentBalanceLimit

/-!
# One family of exact evolutions with uniformly controlled moments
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

/-- All systems have the same entropy production. In addition to the
weak convergence of the populations, the compactness argument supplies
a positive moment coefficient common to the entire family. -/
theorem moment_cluster {ι : Type*} (U : Ultrafilter ι) (hT : 0 ≤ T) (G : ι → System d E)
    (he : ∀ i, (G i).production N T = L.production N T)
    (hK : (L.production N T).Envelope K) :
    ∃ (q : ι → Population N d T) (v : Population N d T),
      (∀ i, (G i).Evolution P T (q i)) ∧
      (∀ i, MomentControl P (shiftFactor K T L.σ) (q i)) ∧
      L.Estimates P T v ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) ∧
      PopulationLimit U q v := by
  have hk (i) : ((G i).production N T).Envelope K := by rw [he]; exact hK
  obtain ⟨q,v,hq,hc,hv,hx,hl,_⟩ := MomentBalance.cluster L P U hT G he
    (fun i => (G i).moment_balance P hT (hk i))
  refine ⟨q,v,fun i => ?_,hc,hv,hx,hl⟩
  obtain ⟨h,hr⟩ := hq i
  exact ⟨h.finite,h.gradient,hr,h.mass,h.energy⟩

end System

end

end Existence

end JabinWang
