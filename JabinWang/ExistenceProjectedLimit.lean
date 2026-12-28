import JabinWang.ExistenceProjectedPair

/-!
# Passing to an unbounded external current through a fixed marginal
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {U : Ultrafilter ι}
  {v : Population N d T} {q : ι → Population N d T}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {π : SpaceTime N d → X} {g : X → ℝ} {k : SpaceTime N d → ℝ}

namespace PopulationLimit

variable (h : PopulationLimit U q v)
include h

/-- Fixed projected marginals allow an integrable factor in weak
density tests. Its truncation error is uniform over the approximants
and the limiting law. -/
theorem projected (hm : Measurable π) (he : ∀ i, (law (q i) T).map π = ν)
    (hk : MemLp k ∞ (region N d T)) (hg : Measurable g) (hi : Integrable g ν) :
    Tendsto (fun i => ∫ z, g (π z) * k z ∂law (q i) T) U
      (𝓝 (∫ z, g (π z) * k z ∂law v T)) := by
  obtain ⟨C,hC⟩ := measurable_bound hk
  let F (a : X → ℝ) (w : Population N d T) := ∫ z, a (π z) * k z ∂law w T
  have he' (w : Population N d T) (hw : (law w T).map π = ν) (n : ℕ) :
      dist (F g w) (F (truncate g n) w) ≤ (∫ y, ‖g y - truncate g n y‖ ∂ν) * C := by
    rw [dist_eq_norm]
    exact projected_difference hm hw hk hC hg hi (truncate_measurable hg n)
      (truncate_integrable hg hi n)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨n,hn⟩ := (((truncate_tail hg hi).mul_const C).eventually
    (gt_mem_nhds (by simpa using hε' : 0 * C < ε / 3))).exists
  have ht : MemLp (fun z => truncate g n (π z)) ∞ (region N d T) :=
    memLp_top_of_bound ((truncate_measurable hg n).comp hm).aestronglyMeasurable _
      (ae_of_all _ fun _ => truncate_bound _ _ _)
  have hc : Tendsto (fun i => F (truncate g n) (q i)) U (𝓝 (F (truncate g n) v)) :=
    h.integral (hk.mul' ht)
  filter_upwards [Metric.tendsto_nhds.mp hc (ε/3) hε'] with i hi'
  refine (dist_triangle4_right (F g (q i)) (F g v)
    (F (truncate g n) (q i)) (F (truncate g n) v)).trans_lt ?_
  have h₁ := (he' _ (he i) n).trans_lt hn
  have h₂ := (he' _ (h.projection hm he) n).trans_lt hn
  linarith only [h₁,h₂,hi']

/-- Simultaneous weak convergence of the populations and strong
convergence in the common marginal of the speed coefficients. -/
theorem projected_varying (hm : Measurable π) (he : ∀ i, (law (q i) T).map π = ν)
    (hk : MemLp k ∞ (region N d T)) (hg : Measurable g) (hi : Integrable g ν)
    {a : ι → X → ℝ} (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Integrable (a i) ν)
    (hl : Tendsto (fun i => ∫ y, ‖g y - a i y‖ ∂ν) U (𝓝 0)) :
    Tendsto (fun i => ∫ z, a i (π z) * k z ∂law (q i) T) U
      (𝓝 (∫ z, g (π z) * k z ∂law v T)) := by
  obtain ⟨C,hC⟩ := measurable_bound hk
  let F (a : X → ℝ) (i : ι) := ∫ z, a (π z) * k z ∂law (q i) T
  have h₀ : Tendsto (fun i => F g i - F (a i) i) U (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h' := hl.mul_const C
    rw [zero_mul] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => norm_nonneg _) ?_
    exact fun i => projected_difference hm (he i) hk hC hg hi (ha i) (hb i)
  simpa only [F,sub_zero,sub_sub_cancel] using (h.projected hm he hk hg hi).sub h₀

theorem truncated (hm : Measurable π) (he : ∀ i, (law (q i) T).map π = ν)
    (hk : MemLp k ∞ (region N d T)) (hg : Measurable g) (hi : Integrable g ν)
    {j : ι → ℕ} (hj : Tendsto j U atTop) :
    Tendsto (fun i => ∫ z, truncate g (j i) (π z) * k z ∂law (q i) T) U
      (𝓝 (∫ z, g (π z) * k z ∂law v T)) :=
  h.projected_varying hm he hk hg hi (fun i => truncate_measurable hg (j i))
    (fun i => truncate_integrable hg hi (j i)) ((truncate_tail hg hi).comp hj)

end PopulationLimit

end Existence

end JabinWang
