import JabinWang.SignTilt
import JabinWang.BoundedDeviation

/-!
# Sharpness of the essential bound for the zero minimum
-/

namespace JabinWang
open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {N : ℕ}

/-- The estimate has the exact quadratic coefficient at a = 0. -/
theorem signEntropy_le (ha : 0 ≤ a) (ha' : a < 1) :
    signEntropy a ≤ (1 + a) / (2 * (1 - a)) * a ^ 2 := by
  have hm : 0 < 1 - a := by linarith
  have hp : 0 < 1 + a := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (mul_pos hp hm)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp hm)
  rw [Real.log_mul hp.ne' hm.ne'] at h₁
  rw [Real.log_div hp.ne' hm.ne'] at h₂
  calc
    _ ≤ ((1 + a) * (1 - a) - 1 + a * ((1 + a) / (1 - a) - 1)) / 2 := by
      unfold signEntropy
      linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha]
    _ = _ := by field_simp; ring

theorem exists_sign_bias (h : 1 / 2 < b) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ signEntropy a < b * a ^ 2 := by
  let a := (2 * b - 1) / (2 * (2 * b + 1))
  have hd : 0 < 2 * (2 * b + 1) := by linarith
  have ha : 0 < a := div_pos (by linarith) hd
  have ha' : a < 1 := (div_lt_one hd).mpr (by linarith)
  have he : a * (2 * (2 * b + 1)) = 2 * b - 1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨a,ha,ha',(signEntropy_le ha.le ha').trans_lt ?_⟩
  apply mul_lt_mul_of_pos_right _ (pow_pos ha 2)
  exact (div_lt_iff₀ (by linarith : 0 < 2 * (1 - a))).mpr (by linarith)

theorem FairSign.negative_deviation (h : FairSign μ φ) (hb : 1 / 2 < b) :
    deviationInfimum μ (rankInteraction b φ) < 0 := by
  obtain ⟨a,ha,ha',hlt⟩ := exists_sign_bias hb
  haveI := h.tilted_probability ha.le ha'.le
  refine lt_of_le_of_lt (iInf₂_le (signTilt μ φ a) (inferInstance :
    IsProbabilityMeasure (signTilt μ φ a))) ?_
  obtain ⟨hd,he⟩ := h.tilt_kl ha.le ha'.le
  rw [deviationFunctional_finite hd,he,h.tilted_interaction ha.le ha'.le]
  exact_mod_cast sub_neg.mpr hlt

theorem FairSign.zero_minimum_iff (h : FairSign μ φ) (hb : 0 ≤ b) :
    deviationInfimum μ (rankInteraction b φ) = 0 ↔ b ≤ 1 / 2 := by
  constructor
  · exact fun hz => le_of_not_gt fun ht => (h.negative_deviation ht).ne hz
  · intro ht
    exact bounded_deviation_minimum (h.rank_measurable b) (h.rank_centered b) hb
      (ae_of_all _ fun z => (h.rank_abs b z.1 z.2).trans_le (abs_of_nonneg hb).le) ht

end JabinWang
