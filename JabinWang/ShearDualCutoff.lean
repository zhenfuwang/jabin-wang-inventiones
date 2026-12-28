import JabinWang.ShearDualMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Recovering transverse moments by signed bounded truncation
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

private noncomputable def dualPower (p y : ℝ) : ℝ :=
  if 0 ≤ y then |y| ^ (p - 1) else - |y| ^ (p - 1)

private theorem dualPower_norm (p y : ℝ) : ‖dualPower p y‖ = ‖y‖ ^ (p - 1) := by
  have hn := Real.rpow_nonneg (abs_nonneg y) (p - 1)
  unfold dualPower
  split <;> simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg hn]

private theorem mul_dualPower (hp : 0 < p) (y : ℝ) : y * dualPower p y = ‖y‖ ^ p := by
  have h : |y| ^ p = |y| ^ (p - 1) * |y| := by
    simpa only [sub_add_cancel] using
      Real.rpow_add_one' (abs_nonneg y) (show p - 1 + 1 ≠ 0 by linarith)
  rw [Real.norm_eq_abs, h, dualPower]
  split
  · next hy => rw [abs_of_nonneg hy, mul_comm]
  · next hy => rw [abs_of_neg (lt_of_not_ge hy)]; ring

private theorem estimate (hpq : p.HolderConjugate q) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (h : a ≤ B * a ^ q⁻¹) : a ≤ B ^ p := by
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha]; exact Real.rpow_nonneg hB _
  have hs : a ^ p⁻¹ ≤ B := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ha q⁻¹)
    rw [← Real.rpow_add ha, hpq.inv_add_inv_eq_one, Real.rpow_one]
    exact h
  rw [← Real.rpow_inv_rpow ha.le hpq.ne_zero]
  exact Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) hs hpq.nonneg

/-- A bound on just the smooth transverse tests controls the full norm
of a signed transverse profile. No power above one is assumed integrable. -/
theorem dual (hpq : p.HolderConjugate q) (hB : 0 ≤ B)
    (hf : Transverse i f) (hm : Measurable f)
    (hu : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hi : Integrable f (torusVolume d))
    (h : ∀ z, PeriodicTest z → Transverse i z → pairing f z ≤ B * moment q z) :
    MemLp f (ENNReal.ofReal p) (torusVolume d) ∧ moment p f ≤ B := by
  let S := fun n : ℕ => {x | ‖f x‖ ≤ n}
  let w := fun x => ‖f x‖ ^ p
  have hw (x) : 0 ≤ w x := Real.rpow_nonneg (norm_nonneg _) _
  have hc : AECover (torusVolume d) atTop S := by
    refine ⟨ae_of_all _ fun x => ?_, fun n => measurableSet_le hm.norm measurable_const⟩
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f x‖)
  have hl (n : ℕ) : IntegrableOn w (S n) (torusVolume d) ∧
      (∫ x in S n, w x ∂torusVolume d) ≤ B ^ p := by
    let z := (S n).indicator (fun x => dualPower p (f x))
    have hz : Measurable z := by
      refine Measurable.indicator ?_ (hc.measurableSet _)
      exact Measurable.ite (measurableSet_le measurable_const hm) (hm.abs.pow_const _)
        (hm.abs.pow_const _).neg
    have hp' {u : Cell d} (hu' : Function.Periodic f u) : Function.Periodic z u :=
      fun x => by simp only [z, indicator, S, mem_setOf_eq, hu' x]
    have hb (x) : ‖z x‖ ≤ (n : ℝ) ^ (p - 1) := by
      by_cases hx : x ∈ S n
      · rw [show z x = dualPower p (f x) from indicator_of_mem hx _, dualPower_norm]
        exact Real.rpow_le_rpow (norm_nonneg _) hx hpq.sub_one_pos.le
      rw [show z x = 0 from indicator_of_notMem hx _, norm_zero]
      exact Real.rpow_nonneg (by positivity) _
    have he : (fun x => f x * z x) = (S n).indicator w := by
      funext x
      by_cases hx : x ∈ S n <;> simp [z,hx,mul_dualPower hpq.pos,w]
    have he' : (fun x => |f x * z x|) = (S n).indicator w := by
      funext x
      rw [show f x * z x = _ from congrFun he x,abs_of_nonneg]
      exact indicator_nonneg (fun _ _ => hw _) _
    have hn : (fun x => ‖z x‖ ^ q) = (S n).indicator w := by
      funext x
      by_cases hx : x ∈ S n
      · simp only [z, indicator_of_mem hx, dualPower_norm, ← Real.rpow_mul (norm_nonneg _),
          hpq.sub_one_mul_conj, w]
      simp [z, hx, Real.zero_rpow hpq.symm.ne_zero]
    have hd := extend hpq.symm.pos hi h (fun s => hp' (hf s)) hz (fun b => hp' (hu b)) hb
    unfold pairing moment at hd
    rw [he, he', hn, integral_indicator (hc.measurableSet _), two_mul, add_sub_cancel_right] at hd
    have hj : Integrable (fun x => f x * z x) (torusVolume d) :=
      hi.mul_of_top_left (memLp_top_of_bound hz.aestronglyMeasurable _ (ae_of_all _ hb))
    rw [he, integrable_indicator_iff (hc.measurableSet _)] at hj
    exact ⟨hj, estimate hpq hB (integral_nonneg hw) hd⟩
  have hb := Eventually.of_forall (f := atTop) fun n => (hl n).2
  have hj := hc.integrable_of_integral_bounded_of_nonneg_ae (B ^ p) (fun n => (hl n).1)
    (ae_of_all _ hw) hb
  have hh := le_of_tendsto (hc.integral_tendsto_of_countably_generated hj) hb
  refine ⟨?_, (Real.rpow_le_rpow (integral_nonneg hw) hh hpq.inv_nonneg).trans_eq
    (Real.rpow_rpow_inv hB hpq.ne_zero)⟩
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.nonneg]
  exact hj

end ShearRegularity

end JabinWang
