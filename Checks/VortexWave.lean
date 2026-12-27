import JabinWang.LipschitzPartial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A periodic log profile with a corner in its derivative

The signed square is continuously differentiable on the real line.
Its composition with the first sine mode has a Lipschitz derivative
which is not differentiable at the origin.
-/

namespace JabinWang.Checks.VortexWave
open MeasureTheory Real Filter Topology
open scoped ContDiff

noncomputable def signedSquare (a : ℝ) := a * |a|

theorem signedSquare_derivative (a : ℝ) : HasDerivAt signedSquare (2 * |a|) a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · convert (hasDerivAt_id' a).mul (hasDerivAt_abs_neg ha) using 1
    rw [abs_of_neg ha]
    ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ => t⁻¹ • (signedSquare (0+t) - signedSquare 0)) = (|·|) := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      simp [signedSquare, ht]
    rw [he]
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  convert (hasDerivAt_id' a).mul (hasDerivAt_abs_pos ha) using 1
  rw [abs_of_pos ha]
  ring

theorem signedSquare_c1 : ContDiff ℝ 1 signedSquare := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm, contDiff_succ_iff_deriv]
  refine ⟨fun a => (signedSquare_derivative a).differentiableAt, by simp, ?_⟩
  rw [show deriv signedSquare = fun a => 2 * |a| from funext fun a =>
    (signedSquare_derivative a).deriv, contDiff_zero]
  exact continuous_const.mul continuous_abs

noncomputable def wave (x : Cell 2) := sin (x 1 * (2 * π))
noncomputable def factor (x : Cell 2) := 4 * π * cos (x 1 * (2 * π))
noncomputable def potential (x : Cell 2) := signedSquare (wave x)

theorem wave_periodic (b : Fin 2 → ℤ) :
    Function.Periodic wave (fun j => (b j : ℝ)) := by
  intro x
  simp only [wave, Pi.add_apply, add_mul, sin_add_int_mul_two_pi]

theorem factor_periodic (b : Fin 2 → ℤ) :
    Function.Periodic factor (fun j => (b j : ℝ)) := by
  intro x
  simp only [factor, Pi.add_apply, add_mul, cos_add_int_mul_two_pi]

theorem wave_c1 : ContDiff ℝ 1 wave := by unfold wave; fun_prop

theorem potential_c1 : ContDiff ℝ 1 potential := signedSquare_c1.comp wave_c1

theorem potential_periodic (b : Fin 2 → ℤ) :
    Function.Periodic potential (fun j => (b j : ℝ)) :=
  fun x => congrArg signedSquare (wave_periodic b x)

theorem partials (x : Cell 2) :
    cellPartial 0 potential x = 0 ∧ cellPartial 1 potential x = |wave x| * factor x := by
  have ht := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).sin)
  have hu := (signedSquare_derivative (wave x)).comp_hasFDerivAt x ht
  simp only [cellPartial, show fderiv ℝ potential x = _ from hu.fderiv]
  simp [factor, wave]
  ring

/-- A nonzero slope at a root rules out differentiability of the absolute value. -/
theorem abs_sine_corner : ¬ DifferentiableAt ℝ (fun t : ℝ => |sin (t * (2 * π))|) 0 := by
  intro h
  let f := fun t : ℝ => sin (t * (2 * π))
  have hf : HasDerivAt f (2 * π) 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * π)).sin
  have h0 : f 0 = 0 := by simp [f]
  have ha : IsLocalMin (fun t => |f t|) 0 := by
    filter_upwards with t
    simp only [h0, abs_zero, abs_nonneg]
  have hb : IsLocalMin (fun t => |f t| - f t) 0 := by
    filter_upwards with t
    simpa only [h0, abs_zero, sub_zero, sub_nonneg] using le_abs_self (f t)
  have he := hb.hasDerivAt_eq_zero (h.hasDerivAt.sub hf)
  have ht := ha.hasDerivAt_eq_zero h.hasDerivAt
  linarith [pi_pos]

theorem corner : ¬ DifferentiableAt ℝ (cellPartial 1 potential) 0 := by
  intro h
  let u : ℝ → Cell 2 := fun t _ => t
  have hu : DifferentiableAt ℝ u 0 := differentiableAt_pi.mpr fun _ => differentiableAt_id
  have hv : DifferentiableAt ℝ factor 0 := by unfold factor; fun_prop
  have hn : factor 0 ≠ 0 := by simp [factor, pi_ne_zero]
  have hh : DifferentiableAt ℝ (fun x => cellPartial 1 potential x / factor x) 0 := by
    simp only [div_eq_mul_inv]
    exact h.mul (hv.inv hn)
  have he : (fun x => |wave x|) =ᶠ[𝓝 (0 : Cell 2)]
      (fun x => cellPartial 1 potential x / factor x) := by
    filter_upwards [hv.continuousAt.eventually_ne hn] with x hx
    rw [(partials x).2, mul_div_cancel_right₀ _ hx]
  have ht : DifferentiableAt ℝ (fun x => |wave x|) (u 0) := hh.congr_of_eventuallyEq he
  have ht' := ht.comp (0 : ℝ) hu
  exact abs_sine_corner ht'

end JabinWang.Checks.VortexWave
