import JabinWang.PeriodicConcentration

/-!
# A point mass cannot be the divergence of a bounded field in dimension greater than one
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} {f : Cell d → ℝ} {r : ℝ}

namespace Concentration

abbrev testCell (d : ℕ) : Set (Cell d) := univ.pi fun _ => Ico (0 : ℝ) 1

theorem center_ne {x : Cell d} (hx : x ∈ testCell d) (hn : x ≠ 0) : center x ≠ 0 := by
  intro hc
  apply hn
  ext j
  have he : x j = (round (x j) : ℝ) := sub_eq_zero.mp (congrFun hc j)
  have hj := hx j trivial
  have hz : round (x j) = 0 := by
    have h₀ : (0 : ℝ) ≤ (round (x j) : ℝ) := hj.1.trans_eq he
    have h₁ : (round (x j) : ℝ) < 1 := he.symm.trans_lt hj.2
    have h₂ : 0 ≤ round (x j) := by exact_mod_cast h₀
    have h₃ : round (x j) < 1 := by exact_mod_cast h₁
    omega
  simpa [hz] using he

/-- Against a weighted measure, the shrinking tests recover exactly its
atom at the origin of the half-open cell. -/
theorem weighted_limit {μ : Measure (Cell d)} (hc : ∀ᵐ x ∂μ, x ∈ testCell d)
    (hf : Integrable f μ) :
    Tendsto (fun r => ∫ x, f x * test d r x ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in ({0} : Set (Cell d)), f x ∂μ)) := by
  rw [← integral_indicator (measurableSet_singleton _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact hf.1.mul (periodic d hr.1).1.continuous.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (test_bound hr.1 hr.2 x)
  filter_upwards [hc] with x hx
  refine tendsto_const_nhds.congr' ?_
  by_cases hn : x = 0
  · subst x
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    simp [test_at_zero d hr.1 hr.2]
  have hh := norm_pos_iff.mpr (center_ne hx hn)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, Ioc_mem_nhdsGT hh] with r hr h
  have hz : r / 4 ≤ ‖center x‖ := by linarith [h.2]
  simp [test_apply hr.1 hr.2 x, scaled_zero hr.1 hz, hn]

theorem density_limit (hd : 0 < d) (hf : Integrable f (torusVolume d)) :
    Tendsto (fun r => ∫ x, f x * test d r x ∂torusVolume d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ∀ᵐ x ∂torusVolume d, x ∈ testCell d :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin d => (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hz : torusVolume d ({0} : Set (Cell d)) = 0 := by
    unfold torusVolume
    exact measure_singleton _
  simpa [hz] using weighted_limit hc hf

theorem variation_limit (hd : 1 < d) :
    Tendsto (fun r => ∑ j, ∫ x, ‖cellPartial j (test d r) x‖ ∂torusVolume d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C := ∑ j, ∫ x, ‖cellPartial j (bump d) x‖
  have hx : Tendsto (fun r : ℝ => r ^ (d - 1) * C) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by omega : d - 1 ≠ 0), zero_mul] using (ht.pow (d - 1)).mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _) ?_ hx
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  unfold C
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (partial_bound hr.1 j).trans_eq ?_
  have he : r ^ d = r * r ^ (d - 1) :=
    (congrArg (r ^ ·) (show d = d - 1 + 1 by omega)).trans (pow_succ' _ _)
  rw [he, mul_assoc, inv_mul_cancel_left₀ hr.1.ne']

end Concentration

namespace NegSobolev

open Concentration

variable {ι : Type*} {F : CellAction d ι}

/-- A divergence of a bounded vector field vanishes on a sequence of
bounded smooth tests concentrating at one point. -/
theorem concentration_limit (h : NegSobolev F) (hd : 1 < d) (i : ι) :
    Tendsto (fun r => F i (test d r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (variation_limit hd).const_mul (negativeNorm F)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  exact h.test_bound i (periodic d hr.1)

/-- A measure representing one row has no atom at the origin, even
when defined by an integrable signed weight. -/
theorem no_weighted_atom (h : NegSobolev F) (hd : 1 < d) (i : ι)
    {μ : Measure (Cell d)} (hc : ∀ᵐ x ∂μ, x ∈ testCell d) (hf : Integrable f μ)
    (he : ∀ φ, PeriodicTest φ → F i φ = ∫ x, f x * φ x ∂μ) :
    (∫ x in ({0} : Set (Cell d)), f x ∂μ) = 0 := by
  refine tendsto_nhds_unique (weighted_limit hc hf) ((h.concentration_limit hd i).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  exact he _ (periodic d hr.1)

theorem dirac_coefficient (h : NegSobolev F) (hd : 1 < d) (i : ι)
    {a : ℝ} (hf : Integrable f (torusVolume d))
    (he : ∀ φ, PeriodicTest φ → F i φ = a * φ 0 + ∫ x, f x * φ x ∂torusVolume d) :
    a = 0 := by
  have hl := (density_limit (by omega) hf).const_add a
  rw [add_zero] at hl
  refine tendsto_nhds_unique hl ((h.concentration_limit hd i).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  simp only [he _ (periodic d hr.1), test_at_zero d hr.1 hr.2, mul_one]

end NegSobolev

end

end JabinWang
