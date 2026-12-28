import JabinWang.ExistenceVaryingLimit
import JabinWang.ExistenceProjectedPair

/-!
# An integrable coefficient under a common upper bound on projected laws
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Existence

variable {N d : ℕ} {T : ℝ} {U : Ultrafilter ℕ}
  {v : Population N d T} {q : ℕ → Population N d T}
  {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {π : SpaceTime N d → X} {g : X → ℝ} {k : SpaceTime N d → ℝ}

theorem PopulationLimit.projection_le (h : PopulationLimit U q v) (hm : Measurable π)
    (he : ∀ i, (law (q i) T).map π ≤ ν) : (law v T).map π ≤ ν := by
  haveI := law_finite v
  refine Measure.le_iff.mpr fun S hS => ?_
  by_cases hs : ν S = ⊤
  · rw [hs]
    exact le_top
  rw [Measure.map_apply hm hS,← ofReal_measureReal,← ENNReal.ofReal_toReal hs]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto (h.sets (hm hS)) (Eventually.of_forall ?_))
  intro i
  have ha := (he i) S
  rw [Measure.map_apply hm hS] at ha
  exact ENNReal.toReal_mono hs ha

theorem projected_error (hm : Measurable π) (he : (law v T).map π ≤ ν)
    (hk : MemLp k ∞ (region N d T))
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ᵐ z ∂region N d T, ‖k z‖ ≤ C)
    (hg : Measurable g) (hi : Integrable g ν) :
    Integrable (fun z => g (π z) * k z) (law v T) ∧
    (∫ z, ‖g (π z) * k z‖ ∂law v T) ≤ (∫ y, ‖g y‖ ∂ν) * C := by
  have hf := hi.mono_measure he
  have hu := projected_integrable hm rfl hk hg hf
  refine ⟨hu, le_trans ?_ (mul_le_mul_of_nonneg_right
    (integral_mono_measure he (ae_of_all _ fun _ => norm_nonneg _) hi.norm) hc)⟩
  rw [integral_map hm.aemeasurable hg.norm.aestronglyMeasurable,← integral_mul_const]
  have hj := (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hf
  refine integral_mono_ae hu.norm (hj.norm.mul_const _) ?_
  filter_upwards [(law_absolutelyContinuous v).ae_le hC] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

/-- No equality of the projected marginals is required. The input
measure can be a sum of a reference law and a multiple of volume. -/
theorem PopulationLimit.dominated_truncations (h : PopulationLimit U q v)
    (hU : (U : Filter ℕ) ≤ atTop) (hm : Measurable π)
    (he : ∀ i, (law (q i) T).map π ≤ ν)
    (hk : MemLp k ∞ (region N d T)) (hk' : Measurable k)
    (hg : Measurable g) (hi : Integrable g ν) :
    Integrable (fun z => g (π z) * k z) (law v T) ∧
    Tendsto (fun n => ∫ z, truncate g n (π z) * k z ∂law (q n) T) U
      (𝓝 (∫ z, g (π z) * k z ∂law v T)) := by
  obtain ⟨C,hC⟩ := measurable_bound hk
  have hc := hC.mono fun _ hz => hz.trans (le_abs_self C)
  refine h.varying (u := fun n z => truncate g n (π z) * k z) hU ?_ ?_ ?_
  · intro n
    exact hk.mul' (memLp_top_of_bound ((truncate_measurable hg n).comp hm).aestronglyMeasurable
      (n:ℝ) (ae_of_all _ fun _ => truncate_bound _ _ _))
  · exact fun n => (((truncate_measurable hg n).comp hm).mul hk').sub ((hg.comp hm).mul hk')
  intro ε hε
  have ht := (truncate_tail hg hi).mul_const |C|
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro i
  obtain ⟨hu,ha⟩ := projected_error hm (he i) hk (abs_nonneg C) hc
    ((truncate_measurable hg n).sub hg) ((truncate_integrable hg hi n).sub hi)
  simp only [← sub_mul]
  refine ⟨hu,ha.trans ?_⟩
  simpa only [norm_sub_rev] using le_of_lt hn

end Existence

end

end JabinWang
