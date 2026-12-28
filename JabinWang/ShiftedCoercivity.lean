import JabinWang.ShiftedDifferential
import JabinWang.ExistenceCoercivity

/-!
# Coercivity of the extra production uniformly in the entropy shifts
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

namespace ShiftMix

variable (M : ShiftMix)

theorem pressure_nonneg (hp : 0 ≤ p) : 0 ≤ M.pressure p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.pos i) (shiftPressure_nonneg (M.positive i) hp)

theorem pressure_upper (hp : 0 ≤ p) :
    M.pressure p ≤ M.curvature p * p ^ 2 := by
  rw [pressure,curvature,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,one_div,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (shiftPressure_upper (M.positive i) hp) (M.pos i)

theorem cost_lower (hp : 0 ≤ p) : M.curvature p * p ^ 2 ≤ 4 * M.cost p := by
  rw [curvature,cost,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,one_div,inv_mul_eq_div,mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (shiftEntropy_lower (M.positive i) hp) (M.pos i)

variable {J : Type*} [Fintype J] {σ f K : ℝ}

/-- Control of the shifted Fisher information only uses the divergence
and its bounded potential. The choice of rate works for every mixture. -/
theorem coercive (hp : 0 < p) (hσ : 0 < σ) (w U : J → ℝ)
    (hK : |f| + ∑ j, U j ^ 2 / (2*σ) ≤ K) :
    M.curvature p * (p ^ 2 + σ/2 * ∑ j, w j ^ 2) ≤
    4 * (K+1) * M.cost p + M.pressure p * f +
      M.curvature p * ∑ j, (σ * w j ^ 2 - p * w j * U j) := by
  have h0 := M.curvature_nonneg hp.le
  have hk : 0 ≤ K := le_trans (by positivity) hK
  have hc := mul_le_mul_of_nonneg_left (M.cost_lower hp.le)
    (by linarith : 0 ≤ K+1)
  have hf : -(M.curvature p * p ^ 2 * |f|) ≤ M.pressure p * f := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonpos_right (M.pressure_upper hp.le)
      (neg_nonpos.mpr (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (neg_abs_le _) (M.pressure_nonneg hp.le))
  have hu : (σ/2 * ∑ j, w j ^ 2) - p ^ 2 * (∑ j, U j ^ 2 / (2*σ)) ≤
      ∑ j, (σ * w j ^ 2 - p * w j * U j) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := young_action hp hσ (w j) (U j)
    have hh := mul_le_mul_of_nonneg_left h hp.le
    have he : p * (σ/2 * action p (w j)) = σ/2 * w j ^ 2 := by
      rw [action]
      field_simp
    rw [mul_add,he] at hh
    linarith only [hh]
  have hb := mul_le_mul_of_nonneg_left hK (mul_nonneg h0 (sq_nonneg p))
  linarith only [hb,hf,hc,mul_le_mul_of_nonneg_left hu h0]

end ShiftMix

end

end Existence

end JabinWang
