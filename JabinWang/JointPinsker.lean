import JabinWang.JointDistance
import JabinWang.RandomLabelTotal

/-!
# Joint convergence in total variation from unnormalized entropy
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal


theorem tendsto_pinsker_zero {f g : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ N in atTop, g N ≤ (2 * f N) ^ (1 / 2 : ℝ)) :
    Tendsto g atTop (𝓝 0) := by
  have hu := (ENNReal.Tendsto.const_mul (a := 2) hf (Or.inr (by norm_num))).ennrpow_const
    (1 / 2 : ℝ)
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) hg

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u : X → ℝ}

/-- Convergence of the full mixture in L¹ for a single integrable entropy bias. -/
theorem RandomLabel.joint (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) :
    Tendsto (fun N => eLpNorm (randomLabel N u - fun _ => (1 : ℝ)) 1
      (Measure.pi fun _ => μ)) atTop (𝓝 0) := by
  refine tendsto_pinsker_zero (total_tendsto hu hp hf) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hr := (randomLabel_entropy hN hu hp hf).1
  exact joint_uniform_le hN (randomLabel_measurable N hu) hr.nonneg hr.mass

end JabinWang
