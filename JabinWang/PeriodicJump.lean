import JabinWang.WeakDivergence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A bounded potential with singular divergence on the unit circle

On the fundamental cell `(0,1]` the potential is `1/2 - x`. It has slope
minus one in the interior and a jump of size one at the identified endpoints.
Integration by parts gives the action of a Dirac mass minus Lebesgue measure.
The trace at zero is essential in the limit of periodic tests.
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

/-- Periodic extension using the representative in `(0,1]`. -/
noncomputable def periodicJump (x : ℝ) : ℝ := Int.fract (-x) - 1 / 2

theorem periodicJump_periodic : Function.Periodic periodicJump 1 := by
  intro x
  rw [periodicJump, periodicJump, show -(x + 1) = -x - 1 by ring, Int.fract_sub_one]

theorem periodicJump_bound (x : ℝ) : ‖periodicJump x‖ ≤ 1 / 2 := by
  rw [Real.norm_eq_abs, periodicJump, abs_le]
  constructor <;> linarith [Int.fract_nonneg (-x), Int.fract_lt_one (-x)]

theorem periodicJump_cell {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    periodicJump x = 1 / 2 - x := by
  have hf : ⌊-x⌋ = -1 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨hx.2, hx.1⟩
  rw [periodicJump, Int.fract, hf]
  push_cast
  ring

theorem periodicJump_mean_zero : (∫ x in (0 : ℝ)..1, periodicJump x) = 0 := by
  have hd (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ => (y - y * y) / 2) (1 / 2 - x) x := by
    have h := hasDerivAt_id' x
    convert (h.sub (h.fun_mul h)).div_const 2 using 1
    ring
  calc
    _ = ∫ x in (0 : ℝ)..1, 1 / 2 - x := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => periodicJump_cell ?_)
      rwa [uIoc_of_le zero_le_one] at hx
    _ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id').intervalIntegrable _ _)]
      norm_num

variable {f g : ℝ → ℝ}

/-- The boundary term for a periodic test is evaluation at zero.
The product rule is applied on the cell before identifying its endpoints. -/
theorem periodic_jump_by_parts (hp : f 0 = f 1)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hg : IntervalIntegrable g volume 0 1) :
    f 0 - (∫ x in (0 : ℝ)..1, f x) = -∫ x in (0 : ℝ)..1, g x * (1 / 2 - x) := by
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi : IntervalIntegrable (fun x => g x * (1 / 2 - x)) volume 0 1 :=
    hg.mul_continuousOn (continuous_const.sub continuous_id').continuousOn
  have hprod (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y => f y * (1 / 2 - y)) (g x * (1 / 2 - x) - f x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    convert (hd x hx).fun_mul ((hasDerivAt_id' x).const_sub (1 / 2)) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi.sub hf)
  change (∫ x in (0 : ℝ)..1, g x * (1 / 2 - x) - f x) = _ at h
  rw [intervalIntegral.integral_sub hi hf, hp] at h
  rw [hp]
  linarith

private theorem jump_test_action (hp : f 0 = f 1)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hg : IntervalIntegrable g volume 0 1) :
    f 0 - (∫ x in (0 : ℝ)..1, f x) =
      -∑ _i : Fin 1, ∫ x in Ioc (0 : ℝ) 1, ⟪g x, periodicJump x⟫ := by
  rw [periodic_jump_by_parts hp hd hg, intervalIntegral.integral_of_le zero_le_one,
    Fin.sum_univ_one]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp [periodicJump_cell hx, RCLike.inner_apply, mul_comm]

/-- The weak divergence of the bounded periodic potential against a limit
of periodic tests. In addition to `L¹` convergence of the values and gradients,
the trace at zero is specified because the divergence has an atom there. -/
theorem periodicJump_weak_divergence {F G : ℕ → ℝ → ℝ}
    (hp : ∀ n, F n 0 = F n 1)
    (hd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (F n) (G n x) x)
    (hG : ∀ n, IntervalIntegrable (G n) volume 0 1)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hval : Tendsto (fun n => ∫ x in (0 : ℝ)..1, ‖F n x - f x‖) atTop (𝓝 0))
    (hgrad : Tendsto (fun n => ∫ x in (0 : ℝ)..1, ‖G n x - g x‖) atTop (𝓝 0))
    (htrace : Tendsto (fun n => F n 0) atTop (𝓝 (f 0))) :
    WeakDivergencePairing (volume.restrict (Ioc (0 : ℝ) 1))
      (fun _ : Fin 1 => periodicJump) (fun _ => g) (f 0 - ∫ x in (0 : ℝ)..1, f x) := by
  let m := volume.restrict (Ioc (0 : ℝ) 1)
  have hm : AEStronglyMeasurable periodicJump m := by
    refine (continuous_const.sub continuous_id' : Continuous (fun x : ℝ => 1 / 2 - x))
      |>.aestronglyMeasurable.congr ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => (periodicJump_cell hx).symm
  have hF (n : ℕ) : Integrable (F n) m := by
    have hc : ContinuousOn (F n) (Icc (0 : ℝ) 1) :=
      fun x hx => (hd n x hx).continuousAt.continuousWithinAt
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hc.intervalIntegrable_of_Icc zero_le_one)
  simp_rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf hg hG
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at hval hgrad
  have hint : Tendsto (fun n => ∫ x in (0 : ℝ)..1, F n x) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hval
    rw [← integral_sub (hF n) hf]
    exact norm_integral_le_integral_norm _
  refine ⟨(fun _ => hm), ⟨1 / 2, fun _ => ae_of_all _ periodicJump_bound⟩, (fun _ => hg),
    (fun n _ => G n), (fun n => F n 0 - ∫ x in (0 : ℝ)..1, F n x),
    (fun n _ => hG n), (fun _ => hgrad), ?_, htrace.sub hint⟩
  exact fun n => jump_test_action (hp n) (hd n)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hG n))

/-- The action on `1 + x - x²` is `1 - 7/6`. Both the trace and the
absolutely continuous part contribute to this value. -/
theorem periodicJump_quadratic :
    WeakDivergencePairing (volume.restrict (Ioc (0 : ℝ) 1))
      (fun _ : Fin 1 => periodicJump) (fun _ x => 1 - 2 * x) (-(1 / 6)) := by
  let p := fun x : ℝ => 1 + x - x * x
  let q := fun x : ℝ => 1 - 2 * x
  have hd (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : HasDerivAt p (q x) x := by
    have h := hasDerivAt_id' x
    unfold p q
    convert (h.const_add 1).sub (h.fun_mul h) using 1
    ring
  have hp : IntervalIntegrable p volume 0 1 :=
    (show Continuous p by unfold p; fun_prop).intervalIntegrable _ _
  have hq : IntervalIntegrable q volume 0 1 :=
    (show Continuous q by unfold q; fun_prop).intervalIntegrable _ _
  have hd' (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y => y + y * y / 2 - y * y * y / 3) (p x) x := by
    have h := hasDerivAt_id' x
    have h₂ := h.fun_mul h
    unfold p
    convert (h.add (h₂.div_const 2)).sub ((h₂.fun_mul h).div_const 3) using 1
    ring
  have he : p 0 - (∫ x in (0 : ℝ)..1, p x) = -(1 / 6) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hp]
    norm_num [p]
  rw [← he]
  exact periodicJump_weak_divergence (F := fun _ => p) (G := fun _ => q)
    (fun _ => by norm_num [p]) (fun _ => hd) (fun _ => hq) hp hq
    (by simp) (by simp [q]) tendsto_const_nhds

end JabinWang
