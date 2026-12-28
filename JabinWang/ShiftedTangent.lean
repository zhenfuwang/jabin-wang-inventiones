import JabinWang.ShiftedTime
import JabinWang.ExistenceGradient

/-!
# The initial and terminal faces in the shifted entropy balance
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

theorem terminal (x : Config N d) : D.primitive (T,x) ≤ 0 := by
  have h := D.positive (T,x)
  rw [primitive,D.u.terminal,mul_zero]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg (D.A_pos _).le (entropy_nonneg h.le))).trans
    (mul_nonneg (D.B_pos _).le (D.M.cost_nonneg h.le)))

theorem time_integral (hT : 0 ≤ T) (x : Config N d) :
    (∫ s in Ioc 0 T, D.temporal (s,x)) ≤ -D.primitive (0,x) := by
  have hi : IntervalIntegrable (fun s => D.temporal (s,x)) volume 0 T :=
    (D.temporal_continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hT,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => D.time_identity x (by rwa [uIcc_of_le hT] at ht)) hi]
  exact (sub_le_sub (D.terminal x) le_rfl).trans_eq (zero_sub _)

theorem tangent (hT : 0 ≤ T) (x : Config N d) (hp : 0 ≤ p) :
    p * D.u.val (0,x) - D.primitive (0,x) ≤ D.h.tail 0 * entropy p + D.M.cost p := by
  have hh := D.positive (0,x)
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hb : D.B 0 = 1 := by simp [B]
  have he := entropy_support hp (log (D.density (0,x)))
  rw [exp_log hh] at he
  have hs := mul_le_mul_of_nonneg_left he (D.h.tail_pos h₀).le
  have hm := D.M.support hh.le hp
  unfold primitive
  rw [← D.identity (0,x)]
  simp only [D.A_eq h₀,hb,one_mul]
  unfold entropy at *
  linarith only [hs,hm]

theorem temporal_bound (P : Initial N d) (hT : 0 ≤ T) :
    (∫ x, P.p x * D.u.val (0,x) ∂base N d) +
      (∫ z, D.temporal z ∂region N d T) ≤
    D.h.tail 0 * P.S + ∑ i, D.M.c i * P.shifted (D.M.R i) := by
  have hi : Integrable (fun x => P.p x * D.u.val (0,x)) (base N d) :=
    P.integrable.mul_of_top_left (spatial_top (D.u.moving.slice 0))
  have hj := D.temporal_integrable
  have hk := D.M.initial_integrable P
  rw [integral_prod_symm _ hj,← integral_add hi hj.integral_prod_right,
    ← P.integral_entropy,← integral_const_mul,← D.M.integral_initial,
    ← integral_add (P.entropy_integrable.const_mul _) hk]
  apply integral_mono_ae (hi.add hj.integral_prod_right) ((P.entropy_integrable.const_mul _).add hk)
  filter_upwards [P.nonneg] with x hx
  simp only [Pi.add_apply]
  exact (add_le_add le_rfl (D.time_integral hT x)).trans
    (by simpa only [sub_eq_add_neg] using D.tangent hT x hx)

end ShiftTrial

end

end Existence

end JabinWang
