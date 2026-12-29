import JabinWang.JFA.ProfilePath

/-!
# A uniform error sequence and the weak space-time limits
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {T t : ℝ}
    {p q : ℝ → Y → ℝ} {u : ℕ → ℝ → Y → ℝ}

theorem variation_le_two {p q : Y → ℝ} (hp : Density m p) (hq : Density m q) :
    variation m p q ≤ 2 := by
  refine (integral_mono (hp.integrable.sub hq.integrable).abs
    (hp.integrable.add hq.integrable) ?_).trans ?_
  · intro y
    simpa only [Pi.add_apply,abs_of_nonneg (hp.nonneg y),abs_of_nonneg (hq.nonneg y)]
      using abs_sub (p y) (q y)
  · rw [integral_add' hp.integrable hq.integrable,hp.mass,hq.mass]
    norm_num

theorem UniformVariation.control (h : UniformVariation m u q T) (hT : 0 ≤ T)
    (hu : ∀ n, DensityPath m (u n) T) (hq : DensityPath m q T) :
    ∃ a : ℕ → ℝ, Tendsto a (refinement : Filter ℕ) (𝓝 0) ∧
      ∀ n t, t ∈ Icc 0 T → variation m (u n t) (q t) ≤ a n := by
  let F := fun n (t : Icc 0 T) => variation m (u n t) (q t)
  letI : Nonempty (Icc 0 T) := ⟨⟨0,left_mem_Icc.mpr hT⟩⟩
  have hb (n) : BddAbove (range (F n)) :=
    ⟨2,forall_mem_range.mpr fun t => variation_le_two
      ((hu n).density _ t.property) (hq.density _ t.property)⟩
  refine ⟨fun n => ⨆ t, F n t,?_,fun n t ht => le_ciSup (hb n) ⟨t,ht⟩⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (by positivity)] with n hn
  have hz : 0 ≤ ⨆ t, F n t :=
    (variation_nonneg m _ _).trans (le_ciSup (hb n) ⟨0,left_mem_Icc.mpr hT⟩)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz]
  refine lt_of_le_of_lt (ciSup_le (c := ε/2) fun t => ?_) (half_lt_self hε)
  have hh := hn t t.property
  rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (variation_nonneg _ _ _)] at hh
  exact hh.le

theorem UniformVariation.cylinder [SigmaFinite m] (h : UniformVariation m u q T)
    (hu : ∀ n, DensityPath m (u n) T) (hq : DensityPath m q T) (ht : t ∈ Icc 0 T) :
    Weak (cylinder m t) refinement (fun n => Function.uncurry (u n)) (Function.uncurry q) := by
  have hi (n) := ((hu n).restrict ht.2).integrable
  have hj := (hq.restrict ht.2).integrable
  refine variation_weak hi hj ?_
  have hl (n) : Integrable (fun z => |Function.uncurry (u n) z - Function.uncurry q z|)
      (JFA.cylinder m t) := ((hi n).sub hj).abs
  have he n : variation (JFA.cylinder m t) (Function.uncurry (u n)) (Function.uncurry q) =
      ∫ s in Icc 0 t, variation m (u n s) (q s) := integral_prod _ (hl n)
  simp_rw [he]
  have hh := uniform_integral (ae_restrict_mem (μ := volume) measurableSet_Icc)
    (fun n => (hl n).integral_prod_left) (integrable_zero _ _ _)
    (TendstoUniformlyOn.mono h (Icc_subset_Icc_right ht.2))
  rw [integral_zero] at hh
  exact hh


end
end JabinWang.JFA.Split
