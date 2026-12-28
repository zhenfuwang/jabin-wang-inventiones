import JabinWang.EnergyHighTest
import JabinWang.InfinitesimalForm

/-!
# Uniform control of high values on the unit ball of the energy norm
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

namespace EnergyTest

open Level

theorem high_cost (hφ : PeriodicTest φ) (ha : 0 < a) (hc : 0 ≤ C)
    (hb : ∀ t, |deriv step t| ≤ C) : cost (high a ∘ φ) ≤ (1 + 2 * C)^2 * cost φ := by
  rw [cost,cost,← integral_const_mul]
  refine integral_mono (energy_integrable (high_test hφ a))
    ((energy_integrable hφ).const_mul _) fun x => ?_
  dsimp only [energy,lengthSq,Function.comp_apply]
  rw [mul_add,mul_sum]
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · have he : 1 ≤ (1 + 2*C)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    exact (sq_le_sq.mpr (high_le ha _)).trans
      (le_mul_of_one_le_left (sq_nonneg _) he)
  rw [high_partial hφ,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    ((high_deriv ha hc hb _).trans (le_abs_self _))) (sq_nonneg _)

theorem indicator_moment (hφ : PeriodicTest φ) (ha : 0 < a) (hd : 0 < d) :
    let u := (above φ a).indicator (fun _ => (1:ℝ))
    Integrable (fun x => ‖u x‖ ^ (d:ℝ)) (torusVolume d) ∧
      (∫ x, ‖u x‖ ^ (d:ℝ) ∂torusVolume d) ≤ cost φ / a ^ 2 := by
  intro u
  have hm : Measurable u := measurable_const.indicator (above_measurable hφ a)
  have hb (x) : ‖u x‖ ^ (d:ℝ) ≤ φ x ^ 2 / a ^ 2 := by
    by_cases h : x ∈ above φ a
    · rw [show u x = 1 from indicator_of_mem h _,norm_one,one_rpow,one_le_div (by positivity)]
      exact sq_le_sq.mpr ((abs_of_pos ha).trans_le h)
    rw [show u x = 0 from indicator_of_notMem h _,norm_zero,zero_rpow
      (Nat.cast_pos.mpr hd : (0:ℝ) < d).ne']
    positivity
  have hi := (square_test hφ).integrable.div_const (a^2)
  have hj : Integrable (fun x => ‖u x‖ ^ (d:ℝ)) (torusVolume d) := by
    refine hi.mono' (hm.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hb x
  refine ⟨hj,(integral_mono hj hi hb).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right (square_le_cost hφ) (sq_nonneg _)

/-- A single relative threshold works for all tests, without bounding
their supremum. -/
theorem high_square (hd : 1 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : Cell d → ℝ, PeriodicTest φ → ∀ a : ℝ, 0 < a →
      cost φ ≤ δ * a ^ 2 →
      (∫ x, high a (φ x) ^ 2 ∂torusVolume d) ≤ ε * cost φ := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  obtain ⟨δ,hδ,h⟩ := FormBound.moment_small hd hd' (by linarith) hε
  refine ⟨δ,hδ,fun φ hφ a ha he => ?_⟩
  let u := (above φ a).indicator (fun _ => (1:ℝ))
  have hm : Measurable u := measurable_const.indicator (above_measurable hφ a)
  obtain ⟨hi,hh⟩ := indicator_moment hφ ha (by omega)
  have hu := h u hm hi (hh.trans ((div_le_iff₀ (by positivity : 0 < a^2)).mpr he))
  refine le_trans ?_ (hu.test _ hφ)
  refine integral_mono (square_test (high_test hφ a)).integrable
    ((square_test hφ).integrable_mul_right hu.integrable.abs) fun x => ?_
  change high a (φ x) ^ 2 ≤ |u x| * φ x ^ 2
  by_cases hx : x ∈ above φ a
  · rw [show u x = 1 from indicator_of_mem hx _,abs_one,one_mul]
    exact sq_le_sq.mpr (high_le ha _)
  rw [high_small ha (not_le.mp hx).le,zero_pow (by decide : 2 ≠ 0)]
  positivity

end EnergyTest

end

end JabinWang
