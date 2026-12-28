import JabinWang.GreenLowerOrder

/-!
# Comparison of the regularized potentials at different orders
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

theorem barrier_eq (δ s : ℝ) (y : Cell m) :
    barrier δ s y = (ceiling m) ^ (-s) + s * potential δ s y := by
  by_cases hs : s = 0
  · simp [hs,barrier]
  rw [potential_eq hs,mul_div_cancel₀ _ hs]
  ring

theorem LowerOrder.potential_le (m : ℕ) (ht : t < s) :
    LowerOrder (m := m) s (fun δ => potential δ t) := by
  have hc := ceiling_pos m
  rcases lt_trichotomy t 0 with h|h|h
  · refine LowerOrder.bounded s (-((ceiling m)^(-t)) / t) fun δ hδ y => ?_
    rw [potential_eq h.ne]
    exact div_le_div_of_nonpos_of_le h.le (by linarith only [barrier_pos hδ.1 t y])
  · subst t
    have hr := half_pos ht
    have hl : LowerOrder (m := m) s (fun _ _ => log (ceiling m)) :=
      LowerOrder.bounded _ _ fun _ _ _ => le_rfl
    refine (hl.add ((LowerOrder.power m (half_lt_self ht)).scale
      (inv_nonneg.mpr hr.le))).mono ?_
    intro δ hδ y
    have hb := log_le_rpow_div (inv_nonneg.mpr (shifted_pos hδ.1 y).le) hr
    rw [log_inv,← Real.rpow_neg_eq_inv_rpow,div_eq_inv_mul] at hb
    rw [potential,if_pos rfl,logBarrier,sub_eq_add_neg]
    exact add_le_add le_rfl hb
  refine ((LowerOrder.power m ht).scale (inv_nonneg.mpr h.le)).mono fun δ _ y => ?_
  rw [potential_eq h.ne',div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_nonneg hc.le _)) (inv_nonneg.mpr h.le)

theorem potential_compare (m : ℕ) (ht : t < s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ y : Cell m,
      potential δ t y ≤ D + s * potential δ s y := by
  obtain ⟨C,hC,hh⟩ := LowerOrder.potential_le m ht 1 one_pos
  refine ⟨C + (ceiling m)^(-s),add_nonneg hC (rpow_nonneg (ceiling_pos m).le _),
    fun δ hδ y => (hh δ hδ y).trans_eq ?_⟩
  rw [one_mul,barrier_eq,add_assoc]

end Shear.Green

end

end JabinWang
