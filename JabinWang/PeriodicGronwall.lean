import JabinWang.PeriodicPath

/-!
# A scalar inequality for square integrals on every time prefix
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {u v w z : ℝ → Config N d → ℝ}

open Real

theorem Path.estimate (h : Path u v T) (ht : t ∈ Icc 0 T)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hder : ∀ s ∈ Ioo 0 t, slope (u s) (v s) ≤ A * normSq (u s) + B) :
    normSq (u t) ≤ exp (A*t) * (normSq (u 0) + B*t) := by
  let G := fun s : ℝ => exp (-(A*s)) * normSq (u s) - B*s
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt G ((exp (-(A*s)) * (-(A*1))) * normSq (u s) +
        exp (-(A*s)) * slope (u s) (v s) - B*1) s := by
    have hh := h.normSq_derivative (show s ∈ Ioo 0 T from ⟨hs.1,hs.2.trans_le ht.2⟩)
    exact (((((hasDerivAt_id' s).const_mul A).neg).exp).mul hh).sub
      ((hasDerivAt_id' s).const_mul B)
  have hc : ContinuousOn G (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).continuousOn.mul
      (h.normSq_continuous.mono (Icc_subset_Icc_right ht.2))).sub
        (continuous_const.mul continuous_id').continuousOn
  have hm : AntitoneOn G (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv]
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hs.1.le))
    linarith only [mul_le_mul_of_nonneg_left (hder s hs) (exp_pos (-(A*s))).le,
      mul_le_mul_of_nonneg_right he hb]
  have he := hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  simp only [G, mul_zero,exp_zero,sub_zero,exp_neg,inv_mul_eq_div,div_one] at he
  have hdiv := (div_le_iff₀ (exp_pos _)).mp (sub_le_iff_le_add.mp he)
  exact hdiv.trans_eq (mul_comm _ _)

end PeriodicFlow

end JabinWang
