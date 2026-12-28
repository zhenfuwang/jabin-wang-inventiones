import JabinWang.ShiftedEntropy
import JabinWang.ExistenceInitial

/-!
# The shifted entropy of an arbitrary finite entropy initial law
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

theorem shiftEntropy_upper (hR : 0 < R) (hp : 0 ≤ p) :
    shiftEntropy R p ≤ p * shiftLog R p := by
  rw [shift_dual]
  exact le_add_of_nonneg_right (shiftPressure_nonneg hR hp)

theorem shiftEntropy_domination (hR : 1 ≤ R) (hp : 0 ≤ p) :
    ‖shiftEntropy R p‖ ≤ entropy p + p := by
  have hr := zero_lt_one.trans_le hR
  rw [Real.norm_of_nonneg (shiftEntropy_nonneg hr hp)]
  refine (shiftEntropy_upper hr hp).trans ?_
  rw [shiftLog_eq hr hp]
  have hl : 1 + p/R ≤ 1 + p := add_le_add le_rfl (div_le_self hp hR)
  refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hl) hp).trans ?_
  have h := entropy_support hp (log (1+p))
  rw [exp_log (by positivity)] at h
  linarith only [h]

theorem shiftEntropy_limit (hp : 0 ≤ p) :
    Tendsto (fun R => shiftEntropy R p) atTop (𝓝 0) := by
  have hu : Tendsto (fun R => p * (p/R)) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => p/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using ht.const_mul p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR using shiftEntropy_nonneg hR hp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR using
    (shiftEntropy_upper hR hp).trans (mul_le_mul_of_nonneg_left (shiftLog_upper hR hp) hp)

namespace Initial

variable {N d : ℕ} (P : Initial N d)

def shifted (R : ℝ) := ∫ x, shiftEntropy R (P.p x) ∂base N d

theorem shifted_measurable (R : ℝ) : Measurable (fun x => shiftEntropy R (P.p x)) := by
  have hm := P.measurable
  unfold shiftEntropy shiftLog
  fun_prop

theorem shifted_integrable (hR : 1 ≤ R) :
    Integrable (fun x => shiftEntropy R (P.p x)) (base N d) :=
  (P.entropy_integrable.add P.integrable).mono' (P.shifted_measurable R).aestronglyMeasurable
    (P.nonneg.mono fun _ hx => shiftEntropy_domination hR hx)

theorem shifted_nonneg (hR : 0 < R) : 0 ≤ P.shifted R :=
  integral_nonneg_of_ae (P.nonneg.mono fun _ hx => shiftEntropy_nonneg hR hx)

theorem shifted_limit : Tendsto P.shifted atTop (𝓝 0) := by
  have hl := tendsto_integral_filter_of_dominated_convergence
    (F := fun R x => shiftEntropy R (P.p x)) (f := fun _ => 0)
    (fun x => entropy (P.p x) + P.p x)
    (Eventually.of_forall fun R => (P.shifted_measurable R).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hR =>
      P.nonneg.mono fun _ hx => shiftEntropy_domination hR hx)
    (P.entropy_integrable.add P.integrable)
    (P.nonneg.mono fun _ hx => shiftEntropy_limit hx)
  simpa only [shifted,integral_zero] using hl

end Initial

end

end Existence

end JabinWang
