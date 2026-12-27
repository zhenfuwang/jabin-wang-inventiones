import Checks.TwoModesProjection

/-!
# A lower bound uniform in the marginal order and in time
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

noncomputable def factor (T : ℝ) := π * weight 1 T 0 * weight 1 T 1 / 8

theorem factor_pos (T : ℝ) : 0 < factor T :=
  div_pos (mul_pos (mul_pos pi_pos (weight_pos T 0)) (weight_pos T 1)) (by norm_num)

theorem first_le (hT : 0 ≤ T) : weight 1 T 0 ≤ 1 :=
  (weight_anti 0 hT).trans (by norm_num [weight, gain])

theorem next_le (hT : 0 ≤ T) : weight 1 T 1 ≤ 1 :=
  (weight_anti 1 hT).trans (by norm_num [weight, gain])

theorem compare_order (hk : 0 < k) (ha : 0 < a) (hs : s ∈ Icc 0 T) :
    factor T * min (√(↑(k+1) : ℝ) * a) 1 ≤
      π * weight 1 s 0 * (min (√k * bias a s) 1 / 4) := by
  have hr : √(↑(k+1) : ℝ) ≤ 2 * √k := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hx : weight 1 T 1 * min (√(↑(k+1) : ℝ) * a) 1 / 2 ≤ min (√k * bias a s) 1 := by
    have hw := weight_pos T 1
    apply le_min
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      calc
        _ ≤ weight 1 s 1 * (2 * √k * a) :=
          mul_le_mul (weight_anti 1 hs.2)
            ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hr ha.le))
            (by positivity) (weight_pos s 1).le
        _ = _ := by unfold bias; ring
    · have hm := mul_le_of_le_one_right hw.le (min_le_right (√(↑(k+1) : ℝ) * a) 1)
      linarith only [hm, next_le (hs.1.trans hs.2)]
  have ht := weight_pos T 1
  unfold factor
  calc
    _ = π * weight 1 T 0 * ((weight 1 T 1 * min (√(↑(k+1) : ℝ) * a) 1 / 2) / 4) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (weight_anti 0 hs.2) pi_pos.le)
      (div_le_div_of_nonneg_right hx (by norm_num)) (by positivity) (mul_pos pi_pos (weight_pos s 0)).le

theorem compare_single (ha : 0 < a) (hs : s ∈ Icc 0 T) :
    factor T * min (√(↑(1:ℕ) : ℝ) * a) 1 ≤ 4 * π * bias a s := by
  have hx : factor T ≤ 4 * π * weight 1 s 1 := by
    unfold factor
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
    have hp := mul_le_of_le_one_right pi_pos.le (first_le (hs.1.trans hs.2))
    have he := mul_le_mul hp (weight_anti 1 hs.2) (weight_pos T 1).le pi_pos.le
    linarith only [he, mul_pos pi_pos (weight_pos s 1)]
  rw [Nat.cast_one, sqrt_one, one_mul]
  refine ((mul_le_mul_of_nonneg_left (min_le_left a 1) (factor_pos T).le).trans
    (mul_le_mul_of_nonneg_right hx ha.le)).trans_eq ?_
  unfold bias
  ring

end JabinWang.Checks.TwoModes
