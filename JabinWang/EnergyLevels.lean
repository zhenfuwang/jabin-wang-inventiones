import JabinWang.EnergySupport
import JabinWang.EnergyDecay

/-!
# The one-step estimate at consecutive dyadic levels
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q r a b A B C : ℝ}

def above (φ : Cell d → ℝ) (a : ℝ) := {x | a ≤ |φ x|}

def weight (p : ℝ) (φ : Cell d → ℝ) (a : ℝ) :=
  a ^ 2 * (torusVolume d).real (above φ a) ^ p⁻¹

def fee (d : ℕ) (p : ℝ) : ℝ := 4 * (8:ℝ) ^ p * (2 * ((d:ℝ) + 1))

theorem above_measurable (hφ : PeriodicTest φ) (a : ℝ) :
    MeasurableSet (above φ a) := measurableSet_le measurable_const hφ.1.continuous.abs.measurable

theorem weight_nonneg (p : ℝ) (φ : Cell d → ℝ) (a : ℝ) : 0 ≤ weight p φ a := by
  unfold weight
  positivity

theorem weight_le (hp : 0 < p) (φ : Cell d → ℝ) (a : ℝ) : weight p φ a ≤ a ^ 2 := by
  have hm := measureReal_mono (μ := torusVolume d) (subset_univ (above φ a))
  rw [measureReal_univ_eq_one] at hm
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.rpow_le_one measureReal_nonneg hm (inv_nonneg.mpr hp.le))

theorem fee_nonneg (d : ℕ) (p : ℝ) : 0 ≤ fee d p := by unfold fee; positivity

theorem deriv_zero (ha : 0 < a) {x : ℝ} (hx : |x| ≤ a ∨ 2 * a ≤ |x|) :
    deriv (band a 1) x = 0 := by
  rw [← abs_eq_zero,band_deriv_abs ha,Nat.cast_one]
  rcases hx with h|h
  · rw [step_left (sub_nonpos.mpr ((div_le_one ha).mpr h)),abs_zero]
  rw [step_right (by linarith [(le_div_iff₀ ha).mpr h]),abs_zero]

theorem band_vanish (hφ : PeriodicTest φ) (ha : 0 < a) (x : Cell d) (hx : x ∉ above φ a) :
    gridCost (band a 1 ∘ φ) x = 0 := by
  have h : |φ x| ≤ a := (not_le.mp hx).le
  have hz : band a 1 (φ x) = 0 := band_small ha (by simpa using h)
  simp [gridCost,hz,band_partial hφ,deriv_zero ha (Or.inl h)]

theorem weight_step (hp : Real.HolderConjugate r p)
    (hd : 1 < d) (hr : (d:ℝ)/2 ≤ r)
    (hφ : PeriodicTest φ) (ha : 0 < a) :
    weight p φ (2 * a) ≤ weight p φ a / 2 + fee d p * cost (band a 1 ∘ φ) := by
  have hq := Real.HolderConjugate.conjExponent (show (1:ℝ) < d by exact_mod_cast hd)
  have ht := level_sq (band_test hφ a 1) hq (above_measurable hφ a)
    (above_measurable hφ (2 * a)) (band_vanish hφ ha) ha.le (fun x hx => by
      change 2 * a ≤ |φ x| at hx
      rw [Function.comp_apply,band_large ha (by norm_num; linarith),abs_of_pos ha])
  have hk : 0 ≤ 2 * ((d:ℝ) + 1) * cost (band a 1 ∘ φ) :=
    mul_nonneg (by positivity) (cost_nonneg _)
  have hle := measureReal_mono (μ := torusVolume d) (subset_univ (above φ (2 * a)))
  rw [measureReal_univ_eq_one] at hle
  simpa only [weight,fee,mul_assoc] using
    absorb hp hq measureReal_nonneg measureReal_nonneg hr hle hk ht

end EnergyTest

end

end JabinWang
