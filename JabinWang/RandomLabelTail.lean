import JabinWang.RandomLabelTangent

/-!
# Vanishing logarithmic tails for any one-site density of finite entropy
-/

namespace JabinWang
namespace RandomLabel

open MeasureTheory Finset Real Filter
open scoped Topology ENNReal

noncomputable section

variable {X : Type*} {N : ℕ} {u : X → ℝ}

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

theorem measurable_weight (N : ℕ) (hu : Measurable u) : Measurable (weight N ∘ u) :=
  hu.div (measurable_const.add hu)

omit [IsProbabilityMeasure μ] in
theorem weight_top (hN : 0 < N) (hu : Measurable u) (hp : ∀ x, 0 ≤ u x) :
    MemLp (weight N ∘ u) ∞ μ := by
  refine memLp_top_of_bound (measurable_weight N hu).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [Function.comp_apply,Real.norm_of_nonneg (weight_bounds hN (hp x)).1]
  exact (weight_bounds hN (hp x)).2

theorem measurable_remainder (N : ℕ) (hu : Measurable u) :
    Measurable (remainder N ∘ u) :=
  hu.mul (measurable_const.add (hu.div_const _)).log

theorem remainder_dominated (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖remainder N s‖ ≤ |s * log s| + 1 := by
  rw [Real.norm_of_nonneg (remainder_nonneg N hs)]
  rcases Nat.eq_zero_or_pos N with rfl|h
  · simp only [remainder,Nat.cast_zero,div_zero,add_zero,log_one,mul_zero]
    positivity
  exact (remainder_bound h hs).trans (add_le_add_right (le_abs_self _) _)

theorem remainder_integrable (N : ℕ) (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) :
    Integrable (remainder N ∘ u) μ :=
  (hf.finite.abs.add (integrable_const (1 : ℝ))).mono'
    (measurable_remainder N hu).aestronglyMeasurable
    (ae_of_all _ fun x => remainder_dominated N (hp x))

theorem remainder_limit (s : ℝ) :
    Tendsto (fun n : ℕ => remainder n s) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => s / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [remainder,add_zero,log_one,mul_zero] using
    ((ht.const_add 1).log (by norm_num)).const_mul s

theorem integral_limit (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) :
    Tendsto (fun n : ℕ => ∫ y, remainder n (u y) ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun y => |u y * log (u y)| + 1)
    (fun n => (measurable_remainder n hu).aestronglyMeasurable)
    (hf.finite.abs.add (integrable_const (1 : ℝ)))
    (fun n => ae_of_all _ fun y => remainder_dominated n (hp y))
    (ae_of_all _ fun y => remainder_limit (u y))

end

end RandomLabel

end JabinWang
