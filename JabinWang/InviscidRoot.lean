import JabinWang.InviscidPeriodicLipschitz

/-!
# Positive roots and the weighted score

A positive Lipschitz density has Lipschitz positive roots. The constants
in this qualitative observation may depend on the minimum of the
density. The quantitative moment estimate will only use the derivative
formula, in which the root cancels the density weight exactly.
-/

namespace JabinWang.Inviscid
open Real MeasureTheory Set
open scoped NNReal

variable {d n : ℕ} {p : Cell d → ℝ} {c B : ℝ}

noncomputable def orderRoot (n : ℕ) (x : ℝ) := exp ((n : ℝ)⁻¹ * log x)

theorem orderRoot_pos (n : ℕ) (x : ℝ) : 0 < orderRoot n x := exp_pos _

theorem orderRoot_pow (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    orderRoot n x ^ n = x := by
  rw [orderRoot, ← exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0),
    one_mul, exp_log hx]

theorem orderRoot_double (n : ℕ) (x : ℝ) :
    orderRoot (2*n) x ^ 2 = orderRoot n x := by
  unfold orderRoot
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
  congr 1
  ring

theorem orderRoot_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (orderRoot n) (orderRoot n x * ((n : ℝ)⁻¹ * x⁻¹)) x :=
  ((hasDerivAt_log hx.ne').const_mul (n : ℝ)⁻¹).exp

theorem orderRoot_lipschitz (n : ℕ) (hc : 0 < c) (B : ℝ) :
    ∃ K, LipschitzOnWith K (orderRoot n) (Icc c B) := by
  let g := fun x => orderRoot n x * ((n : ℝ)⁻¹ * x⁻¹)
  have hg : ContinuousOn g (Icc c B) := by
    have hx : ∀ x ∈ Icc c B, x ≠ 0 := fun _ h => (hc.trans_le h.1).ne'
    have hl : ContinuousOn log (Icc c B) := continuousOn_id.log hx
    exact (continuous_exp.comp_continuousOn (continuousOn_const.mul hl)).mul
      (continuousOn_const.mul (continuousOn_id.inv₀ hx))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨C.toNNReal, (convex_Icc c B).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := g) (fun _ h => (orderRoot_deriv n (hc.trans_le h.1)).hasDerivWithinAt)
    (fun x h => NNReal.coe_le_coe.mp ((hC x h).trans (Real.le_coe_toNNReal _)))⟩

theorem CellLipschitz.root (hp : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (n : ℕ) : CellLipschitz (fun x => orderRoot n (p x)) := by
  obtain ⟨B,hb⟩ := hp.bounded
  obtain ⟨K,hK⟩ := orderRoot_lipschitz n hc B
  obtain ⟨hq,C,hC⟩ := hp
  have hv (x) : p x ∈ Icc c B := ⟨hl x, (Real.le_norm_self _).trans (hb x)⟩
  refine ⟨fun b x => congrArg (orderRoot n) (hq b x), K * C, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [NNReal.coe_mul, mul_assoc]
  exact (hK.dist_le_mul _ (hv x) _ (hv y)).trans (mul_le_mul_of_nonneg_left
    (hC.dist_le_mul x y) K.coe_nonneg)

theorem orderRoot_partial {x : Cell d} (hx : 0 < p x) (hd : DifferentiableAt ℝ p x)
    (n : ℕ) (j : Fin d) :
    cellPartial j (fun y => orderRoot n (p y)) x =
      orderRoot n (p x) / n * (cellPartial j p x / p x) := by
  have hd' := (orderRoot_deriv n hx).comp_hasFDerivAt x hd.hasFDerivAt
  unfold cellPartial
  rw [show fderiv ℝ (fun y => orderRoot n (p y)) x = _ from hd'.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end JabinWang.Inviscid
