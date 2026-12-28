import JabinWang.EnergyLevels

/-!
# Smooth tests supported above a prescribed level
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

namespace EnergyTest

open Level

/-- A smooth cutoff that agrees with the identity beyond twice the level. -/
def high (a t : ℝ) := t * band a 1 t / a

theorem high_smooth (a : ℝ) : ContDiff ℝ ∞ (high a) :=
  (contDiff_id.mul (band_smooth a 1)).div_const a

theorem high_small (ha : 0 < a) {x : ℝ} (hx : |x| ≤ a) : high a x = 0 := by
  simp only [high,band_small ha (k := 1) (by simpa using hx),mul_zero,zero_div]

theorem high_large (ha : 0 < a) {x : ℝ} (hx : 2 * a ≤ |x|) : high a x = x := by
  rw [high,band_large ha (by norm_num; linarith),mul_div_cancel_right₀ _ ha.ne']

theorem high_le (ha : 0 < a) (x : ℝ) : |high a x| ≤ |x| := by
  rw [high,abs_div,abs_of_pos ha,abs_mul,div_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_left (band_le ha _ x) (abs_nonneg _)

theorem high_deriv (ha : 0 < a) (hc : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C)
    (x : ℝ) : |deriv (high a) x| ≤ 1 + 2 * C := by
  have hd := ((band_smooth a 1).differentiable (by simp) x).hasDerivAt
  have hx : |x * deriv (band a 1) x| ≤ 2 * a * C := by
    rcases le_total (2 * a) |x| with he|he
    · rw [deriv_zero ha (Or.inr he),mul_zero,abs_zero]
      positivity
    rw [abs_mul,band_deriv_abs ha]
    exact mul_le_mul he (hb _) (abs_nonneg _) (by positivity)
  have he : deriv (high a) x = (1 * band a 1 x + x * deriv (band a 1) x) / a :=
    (((hasDerivAt_id' x).mul hd).div_const a).deriv
  rw [he,one_mul,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact (abs_add_le _ _).trans ((add_le_add (band_le ha _ _) hx).trans_eq (by ring))

theorem high_test (hφ : PeriodicTest φ) (a : ℝ) : PeriodicTest (high a ∘ φ) :=
  ⟨(high_smooth a).comp hφ.1,fun b x => congrArg (high a) (hφ.2 b x)⟩

theorem high_partial (hφ : PeriodicTest φ) (a : ℝ) (j : Fin d) (x : Cell d) :
    cellPartial j (high a ∘ φ) x = deriv (high a) (φ x) * cellPartial j φ x := by
  have hd := ((high_smooth a).differentiable (by simp) (φ x)).hasDerivAt
  have he := hd.comp_hasFDerivAt x (hφ.1.differentiable (by simp) x).hasFDerivAt
  rw [cellPartial,he.fderiv]
  simp [cellPartial]

end EnergyTest

end

end JabinWang
