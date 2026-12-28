import JabinWang.ExistencePopulationLimit
import JabinWang.ExistenceEnergy
import JabinWang.ExistenceSymmetric

/-!
# Common entropy bounds and symmetry for changing external fields
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {U : Ultrafilter ι}
  {v : Population N d T} {q : ι → Population N d T}

namespace System

variable (K : System d E) (P : Initial N d)

theorem conditional_balance (hT : 0 ≤ T) :
    Balance P.S (K.production N T)
      (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v))
      (K.residual P) := by
  by_cases hp : ExchangeableDensity (torusVolume d) P.p
  · simpa only [hp,true_implies] using K.symmetric_balance P hT hp
  simpa only [hp,false_implies,and_true] using K.balance P hT

/-- Limits of exact evolutions preserve all the entropy and gradient
constraints. When the initial data are symmetric the limit can be
chosen symmetric as well, with no uniqueness assumption. -/
theorem cluster (U : Ultrafilter ι) (hT : 0 ≤ T) (L : ι → System d E)
    (he : ∀ i, (L i).production N T = K.production N T) :
    ∃ (q : ι → Population N d T) (v : Population N d T),
      (∀ i, (L i).Evolution P T (q i)) ∧ K.Estimates P T v ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn (density P v) T) ∧
      PopulationLimit U q v := by
  haveI := Filter.nonempty_of_neBot (U : Filter ι)
  have hb (i : ι) : Balance P.S (K.production N T)
      (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v))
      ((L i).residual P) := by
    rw [← he i]
    exact (L i).conditional_balance P hT
  obtain ⟨q,v,hq,hf,⟨hg,hs⟩,hp,hc⟩ := Balance.cluster U hb
  have hl : PopulationLimit U q v := hc
  have hm := hl.mass hT P L fun i => (hq i).2.2.1
  refine ⟨q,v,?_,⟨hf,hg,hm,(K.production N T).recover hT hf hp⟩,
    fun he' => (hs he').exchangeable P,hl⟩
  intro i
  obtain ⟨hf',⟨hg',_⟩,hr,hp'⟩ := hq i
  refine ⟨hf',hg',hr,(L i).mass_ae P hT hr,?_⟩
  rw [he i]
  exact (K.production N T).recover hT hf' hp'

end System

end Existence

end JabinWang
