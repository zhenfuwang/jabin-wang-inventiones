import JabinWang.ExistenceCluster
import JabinWang.ExistenceLaw
import JabinWang.ExistenceMass

/-!
# Weak observables preserve normalization and prescribed projections
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {U : Ultrafilter ι}
  {v : Population N d T} {q : ι → Population N d T}

/-- Convergence against every bounded linear test of the density
and the gradient, including the residuals of each fixed system. -/
def PopulationLimit (U : Ultrafilter ι) (q : ι → Population N d T)
    (v : Population N d T) : Prop :=
  ∀ F, Observable F → Tendsto (fun i => F (q i)) U (𝓝 (F v))

theorem law_finite (v : Population N d T) : IsFiniteMeasure (law v T) :=
  isFiniteMeasure_withDensity_ofReal v.mass.hasFiniteIntegral

namespace PopulationLimit

variable (h : PopulationLimit U q v)
include h

theorem integral {k : SpaceTime N d → ℝ} (hk : MemLp k ∞ (region N d T)) :
    Tendsto (fun i => ∫ z, k z ∂law (q i) T) U (𝓝 (∫ z, k z ∂law v T)) := by
  simp only [integral_law]
  exact h _ (Observable.density hk)

theorem sets {A : Set (SpaceTime N d)} (hA : MeasurableSet A) :
    Tendsto (fun i => (law (q i) T).real A) U (𝓝 ((law v T).real A)) := by
  have hk : MemLp (A.indicator (1 : SpaceTime N d → ℝ)) ∞ (region N d T) :=
    (memLp_const (1 : ℝ)).indicator hA
  simpa only [integral_indicator_one hA] using h.integral hk

theorem projection {X : Type*} [MeasurableSpace X] {π : SpaceTime N d → X}
    {ν : Measure X} (hm : Measurable π) (he : ∀ i, (law (q i) T).map π = ν) :
    (law v T).map π = ν := by
  haveI := law_finite v
  ext A hA
  obtain ⟨j⟩ := Filter.nonempty_of_neBot (U : Filter ι)
  haveI := law_finite (q j)
  haveI : IsFiniteMeasure ν := he j ▸ Measure.isFiniteMeasure_map _ _
  rw [Measure.map_apply hm hA,← ofReal_measureReal,← ofReal_measureReal (μ := ν)]
  refine congrArg ENNReal.ofReal (tendsto_nhds_unique_of_eventuallyEq
    (h.sets (hm hA)) tendsto_const_nhds (Eventually.of_forall fun i => ?_))
  dsimp only [Measure.real]
  rw [← he i,Measure.map_apply hm hA]

theorem mass (hT : 0 ≤ T) (P : Initial N d) (L : ι → System d E)
    (he : ∀ i u, (L i).residual P u (q i) = 0) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1 := by
  obtain ⟨j⟩ := Filter.nonempty_of_neBot (U : Filter ι)
  refine System.mass_of_time hT fun r hr ht => ?_
  let u := Test.time N d hr ht
  rw [← (L j).residual_time P hr ht]
  refine tendsto_nhds_unique_of_eventuallyEq (h _ ((L j).residual_observable P u))
    tendsto_const_nhds (Eventually.of_forall fun i => ?_)
  have hi := he i u
  dsimp only [u] at hi ⊢
  rwa [System.residual_time] at hi ⊢

end PopulationLimit

end Existence

end JabinWang
