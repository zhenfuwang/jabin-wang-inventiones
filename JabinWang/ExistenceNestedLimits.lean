import JabinWang.ExistenceFeasible

/-!
# Observable limits and common bounds for varying balance constraints
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J Y : Type*} [Fintype J] {T S : ℝ}
  {D : State (slab μ T) J → Prop} {P : Production (slab μ T) J}
  {R : Y → State (slab μ T) J → ℝ}

/-- If the trials for each problem converge and the combined trials
converge, then the individual limits converge to their common outer
limit. Both assertions are about a single real observable. -/
theorem tendsto_of_bind {X : Type*} {L : Ultrafilter ι} {V : ι → Ultrafilter X}
    {f : X → ℝ} {a : ι → ℝ} {b : ℝ}
    (ha : ∀ i, Tendsto f (V i) (𝓝 (a i)))
    (hb : Tendsto f (L.bind V) (𝓝 b)) :
    Tendsto a L (𝓝 b) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · obtain ⟨d,hd,hd'⟩ := exists_between hc
    have h : ∀ᶠ i in (L : Filter ι), ∀ᶠ x in (V i : Filter X), d < f x :=
      hb.eventually (lt_mem_nhds hd')
    exact h.mono fun i hi => hd.trans_le (ge_of_tendsto (ha i) (hi.mono fun _ hx => hx.le))
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have h : ∀ᶠ i in (L : Filter ι), ∀ᶠ x in (V i : Filter X), f x < d :=
    hb.eventually (gt_mem_nhds hd)
  exact h.mono fun i hi => lt_of_le_of_lt (le_of_tendsto (ha i)
    (hi.mono fun _ hx => hx.le)) hd'

namespace Balance

noncomputable def massResidual (c : ℝ) (v : State (slab μ T) J) :=
  c * ((∫ z, v.p z ∂slab μ T) - T)

/-- Retain only the mass tests. Together with the production penalties
these give uniform control, independently of all other tests. -/
theorem restrict_mass (h : Balance S P D R) :
    Balance S P D massResidual := by
  refine ⟨h.time,h.domain,?_,?_,?_,fun c => ⟨c,fun _ => rfl⟩,?_⟩
  · intro c
    obtain ⟨y,hy⟩ := h.mass c
    have he : R y = massResidual c := funext hy
    exact he ▸ h.observable y
  · exact fun c d => ⟨c + d,fun _ => add_mul _ _ _⟩
  · exact fun c d => ⟨d * c,fun _ => mul_assoc _ _ _⟩
  intro c w
  obtain ⟨y,hy⟩ := h.mass c
  obtain ⟨u,hd,hu⟩ := h.single y w
  exact ⟨u,hd,by rw [hy] at hu; exact hu⟩

end Balance

end Existence

end JabinWang
