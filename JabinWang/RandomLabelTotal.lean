import JabinWang.RandomLabelCorrection

/-!
# Vanishing total entropy of the entire random-label mixture
-/

namespace JabinWang
namespace RandomLabel

open MeasureTheory Finset Real Filter
open scoped Topology ENNReal

noncomputable section

variable {X : Type*} {N : ℕ} {u : X → ℝ}

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

/-- The majorant has an exact negative correction from the remaining
labels. This estimate concerns the full joint entropy before division
by the number of particles. -/
theorem corrected (hN : 0 < N) (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) :
    (absoluteKL ν (randomLabel N u)).toReal ≤
      (∫ y, remainder N (u y) ∂μ) - ∫ y, weight N (u y) ∂μ := by
  have hr := (randomLabel_entropy hN hu hp hf).1
  have hi (i : Fin N) (_ : i ∈ univ) := (majorant_integral hu hp hf i).1
  rw [(absoluteKL_formula hr.nonneg hr.mass).2]
  refine (integral_mono hr.finite ((integrable_finset_sum _ hi).div_const _)
    (entropy_majorant hN hp)).trans_eq ?_
  rw [integral_div,integral_finset_sum _ hi]
  simp only [fun i => (majorant_integral hu hp hf i).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hN).ne'

theorem total_bound (hN : 0 < N) (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) :
    absoluteKL ν (randomLabel N u) ≤ ENNReal.ofReal (∫ y, remainder N (u y) ∂μ) := by
  have hr := (randomLabel_entropy hN hu hp hf).1
  have ht := (absoluteKL_formula hr.nonneg hr.mass).1.mpr hr.finite
  rw [← ENNReal.ofReal_toReal ht]
  exact ENNReal.ofReal_le_ofReal ((corrected hN hu hp hf).trans (sub_le_self _
    (integral_nonneg fun x => (weight_bounds hN (hp x)).1)))

/-- No boundedness or second moment of the biased density is required. -/
theorem total_tendsto (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) :
    Tendsto (fun N => absoluteKL (Measure.pi fun _ : Fin N => μ) (randomLabel N u))
      atTop (𝓝 0) := by
  have hl := ENNReal.tendsto_ofReal (integral_limit hu hp hf)
  rw [ENNReal.ofReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN using total_bound hN hu hp hf

end

end RandomLabel

end JabinWang
