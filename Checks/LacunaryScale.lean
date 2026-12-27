import Checks.LacunaryOmitted
import JabinWang.MarginalScale

/-!
# A logarithmic cutoff and growing marginal orders
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


namespace Slow

def cutoff (N : ℕ) := Nat.log 4096 N

def order (N : ℕ) := 2 ^ cutoff N

noncomputable def scale (N : ℕ) : ℝ := 64 ^ cutoff N

theorem cutoff_limit : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (4096^n)] with N hN
  exact Nat.le_log_of_pow_le (by decide) hN

theorem order_limit : Tendsto order atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [cutoff_limit.eventually (eventually_ge_atTop n)] with N hn
  exact hn.trans Nat.lt_two_pow_self.le

theorem order_positive (N : ℕ) : 0 < order N := by unfold order; positivity

theorem scale_positive (N : ℕ) : 0 < scale N := by unfold scale; positivity

theorem scale_limit : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 64)).comp cutoff_limit

variable {N : ℕ}

theorem order_le (hN : 0 < N) : order N ≤ N :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ 4096) _).trans (Nat.pow_log_le_self _ hN.ne')

theorem scale_sq (hN : 0 < N) : scale N ^ 2 ≤ N := by
  rw [scale, ← pow_mul, mul_comm, pow_mul, show (64:ℝ)^2 = 4096 by norm_num]
  exact_mod_cast Nat.pow_log_le_self 4096 hN.ne'

theorem scale_sqrt (hN : 0 < N) : scale N ≤ √N ∧ √N < 64 * scale N := by
  have hp := scale_positive N
  refine ⟨Real.le_sqrt_of_sq_le (scale_sq hN), (Real.sqrt_lt (by positivity)
    (by positivity)).mpr ?_⟩
  have hu : (N:ℝ) < 4096 ^ (cutoff N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4096) N
  rw [mul_pow, scale, ← pow_mul, mul_comm (cutoff N), pow_mul,
    show (64 : ℝ)^2 = 4096 by norm_num, ← pow_succ']
  exact hu

theorem beyond (S : ℝ) : ∀ᶠ N in atTop, S / N < 1 / 128 / scale N := by
  filter_upwards [eventually_gt_atTop 0, scale_limit.eventually (eventually_gt_atTop (128*S))]
    with N hn hs
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (scale_positive N)]
  nlinarith only [mul_lt_mul_of_pos_right hs (scale_positive N), scale_sq hn]

theorem ratio : Tendsto (fun N => (order N : ℝ)^3 / scale N) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (8:ℝ)/64) (by norm_num)).comp cutoff_limit
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply, order, scale, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  rw [← pow_mul, mul_comm (cutoff N), pow_mul]
  norm_num

end Slow

end Checks.Lacunary

end JabinWang
