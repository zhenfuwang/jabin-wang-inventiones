import JabinWang.MorreyConeSum

/-!
# The critical energy of a finite sum of conical cutoffs
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}

def coneBall (n : ℕ) : Set (Cell 2) := {x | ‖torusPoint x‖ ≤ 1 / scale n}

theorem coneBall_measurable (n) : MeasurableSet (coneBall n) :=
  measurableSet_le continuous_torusPoint.norm.measurable measurable_const

theorem coneSlope_integrable (n) :
    Integrable (fun x => coneSlope n x ^ 2) (torusVolume 2) := by
  refine Integrable.of_bound ((coneSlope_measurable n).pow_const
    (2:ℕ)).aestronglyMeasurable ((2 * scale n) ^ 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (coneSlope_nonneg _ _) (coneSlope_bound n x) 2

def shellCost (n : ℕ) : Cell 2 → ℝ := (coneBall n).indicator (fun _ => (4 * scale n)^2)

theorem shellCost_integrable (n) : Integrable (shellCost n) (torusVolume 2) :=
  (integrable_const _).indicator (coneBall_measurable n)

theorem shellCost_bound (n) : (∫ x, shellCost n x ∂torusVolume 2) ≤ 64 := by
  have hs := scale_pos n
  have he : (torusVolume 2).real (coneBall n) ≤ (2 * (1 / scale n)) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
      (torusBall_volume_le 2 (one_div_nonneg.mpr hs.le))
  rw [shellCost,integral_indicator_const _ (coneBall_measurable n),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem coneSlope_square (n x) :
    coneSlope (n+1) x ^ 2 ≤ coneSlope n x ^ 2 + shellCost n x := by
  by_cases h : x ∈ coneBall n
  · rw [shellCost,indicator_of_mem h]
    refine le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (coneSlope_nonneg _ _) ?_ 2)
    rw [show 4 * scale n = 2 * scale (n+1) by rw [scale_succ]; ring]
    exact coneSlope_bound _ _
  · rw [shellCost,indicator_of_notMem h,add_zero]
    exact (congrArg (· ^ 2) (coneSlope_stable (lt_of_not_ge h))).le

/-- Although oscillation is n, the squared gradient integral grows at
most linearly in n. Each additional cone costs at most 64. -/
theorem coneSlope_energy (n : ℕ) : (∫ x, coneSlope n x ^ 2 ∂torusVolume 2) ≤ 64 * n := by
  induction n with
  | zero => simp [coneSlope,weakGradientSize,coneGradient]
  | succ n ih =>
    have h := integral_mono (coneSlope_integrable (n+1))
      ((coneSlope_integrable n).add (shellCost_integrable n)) (coneSlope_square n)
    simp only [Pi.add_apply] at h
    rw [integral_add (coneSlope_integrable n) (shellCost_integrable n)] at h
    exact h.trans ((add_le_add ih (shellCost_bound n)).trans_eq (by push_cast; ring))

end
end Morrey
end JabinWang
