import JabinWang.ExistenceNestedLimits

/-!
# Weak compactness of separated solutions for varying equations
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J Y : Type*} [Fintype J] {T S : ℝ}
  {D : State (slab μ T) J → Prop} {P : Production (slab μ T) J}
  {R : Y → State (slab μ T) J → ℝ}

namespace Balance

/-- For equations sharing the initial entropy, production and domain,
choose exact solutions converging along any prescribed ultrafilter.
The weak limit has finite cost and satisfies all the common domain
and entropy constraints. The equation is left for a separate limit
argument because its coefficients may vary with the index. -/
theorem cluster [Nonempty ι] (L : Ultrafilter ι)
    {A : ι → Y → State (slab μ T) J → ℝ} (h : ∀ i, Balance S P D (A i)) :
    ∃ (q : ι → State (slab μ T) J) (v : State (slab μ T) J),
      (∀ i, (q i).FiniteCost ∧ D (q i) ∧ (∀ y, A i y (q i) = 0) ∧
        ∀ w : TimeWeight T, P.penalty S w (q i) ≤ 0) ∧
      v.FiniteCost ∧ D v ∧ (∀ w : TimeWeight T, P.penalty S w v ≤ 0) ∧
      ∀ F, Observable F → Tendsto (fun i => F (q i)) L (𝓝 (F v)) := by
  choose q U hf hd hr hp hc ha he using fun i => (h i).approach
  let V := L.bind U
  have hb := (h (Classical.arbitrary ι)).restrict_mass
  have hm (c : ℝ) (w : TimeWeight T) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u in (V : Filter (Trial (slab μ T) J)),
        massResidual c u.toState + P.penalty S w u.toState ≤ ε := by
    change ∀ᶠ i in (L : Filter ι), ∀ᶠ u in (U i : Filter (Trial (slab μ T) J)), _
    refine Eventually.of_forall fun i => ?_
    obtain ⟨y,hy⟩ := (h i).mass c
    filter_upwards [he i y w ε hε] with u hu
    rw [hy] at hu
    exact hu
  obtain ⟨B,hB⟩ := hb.control V (fun y => hm y.1 y.2 1 one_pos)
  obtain ⟨v,hv,hcv⟩ := Control.limit (U := V) hB
  have hdv : ∀ᶠ u in (V : Filter (Trial (slab μ T) J)), D u.toState := by
    change ∀ᶠ i in (L : Filter ι), ∀ᶠ u in (U i : Filter (Trial (slab μ T) J)), D u.toState
    exact Eventually.of_forall ha
  refine ⟨q,v,(fun i => ⟨hf i,hd i,hr i,hp i⟩),hv,hb.domain.closed hcv hdv,?_,?_⟩
  · intro w
    apply ((P.penalty_functional S w).lower hcv).nonpos
    intro ε hε
    simpa only [massResidual,zero_mul,zero_add,id_eq] using hm 0 w ε hε
  intro F hF
  exact tendsto_of_bind (V := U) (f := fun u => F u.toState)
    (fun i => hF.tendsto (hc i)) (hF.tendsto hcv)

end Balance

end Existence

end JabinWang
