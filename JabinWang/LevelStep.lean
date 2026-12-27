import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Smooth tests for disjoint bands of levels

A step is zero near the left endpoint and one near the right endpoint.
The two-sided cutoffs detect both signs of a scalar test. At a fixed
value at most one band can have a nonzero derivative.
-/

namespace JabinWang.Level
open Real Set Filter Finset
open scoped ContDiff Topology

noncomputable def step (t : ℝ) := smoothTransition (3 * t - 1)

theorem step_smooth : ContDiff ℝ ∞ step :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const)

theorem step_nonneg (t : ℝ) : 0 ≤ step t := smoothTransition.nonneg _

theorem step_le (t : ℝ) : step t ≤ 1 := smoothTransition.le_one _

theorem step_zero {t : ℝ} (ht : t ≤ 0) : step t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem step_one {t : ℝ} (ht : 1 ≤ t) : step t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem step_left {t : ℝ} (ht : t ≤ 0) : deriv step t = 0 := by
  have he : step =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds (show t < 1 / 3 by linarith)] with s hs
    exact smoothTransition.zero_of_nonpos (by linarith)
  rw [he.deriv_eq, deriv_const]

theorem step_right {t : ℝ} (ht : 1 ≤ t) : deriv step t = 0 := by
  have he : step =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds (show 2 / 3 < t by linarith)] with s hs
    exact smoothTransition.one_of_one_le (by linarith)
  rw [he.deriv_eq, deriv_const]

theorem step_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv step t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (step_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [step_left ht, abs_zero]
    exact le_max_left _ _
  rcases le_total 1 t with he | he
  · rw [step_right he, abs_zero]
    exact le_max_left _ _
  exact (hC t ⟨ht,he⟩).trans (le_max_right _ _)

noncomputable def band (a : ℝ) (k : ℕ) (x : ℝ) :=
  a * (step (x / a - k) + step (-x / a - k))

theorem band_smooth (a : ℝ) (k : ℕ) : ContDiff ℝ ∞ (band a k) := by
  have := step_smooth
  unfold band
  fun_prop

variable {a x C : ℝ} {k : ℕ}

theorem band_eq (ha : 0 < a) (k : ℕ) (x : ℝ) :
    band a k x = a * step (|x| / a - k) := by
  unfold band
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, step_zero (sub_nonpos.mpr
      ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ha.le).trans (Nat.cast_nonneg k))),
      add_zero]
  rw [abs_of_nonpos hx, step_zero (sub_nonpos.mpr
    ((div_nonpos_of_nonpos_of_nonneg hx ha.le).trans (Nat.cast_nonneg k))), zero_add]

theorem band_large (ha : 0 < a) (hx : ((k : ℝ) + 1) * a ≤ |x|) :
    band a k x = a := by
  rw [band_eq ha, step_one (by linarith [(le_div_iff₀ ha).mpr hx]), mul_one]

theorem band_small (ha : 0 < a) (hx : |x| ≤ (k : ℝ) * a) :
    band a k x = 0 := by
  rw [band_eq ha, step_zero (sub_nonpos.mpr ((div_le_iff₀ ha).mpr hx)), mul_zero]

theorem band_le (ha : 0 < a) (k : ℕ) (x : ℝ) : |band a k x| ≤ a := by
  rw [band_eq ha, abs_of_nonneg (mul_nonneg ha.le (step_nonneg _))]
  exact mul_le_of_le_one_right ha.le (step_le _)

theorem band_deriv (ha : 0 < a) (k : ℕ) (x : ℝ) :
    deriv (band a k) x = deriv step (x / a - k) - deriv step (-x / a - k) := by
  have hd (y) := (step_smooth.differentiable (by simp) y).hasDerivAt
  have hp := (hd _).comp x (((hasDerivAt_id' x).div_const a).sub_const (k : ℝ))
  have hn := (hd _).comp x (((hasDerivAt_id' x).neg.div_const a).sub_const (k : ℝ))
  have he := ((hp.add hn).const_mul a).deriv
  rw [show deriv (band a k) x = _ from he]
  simp only [Pi.neg_apply]
  field_simp
  ring

end JabinWang.Level
