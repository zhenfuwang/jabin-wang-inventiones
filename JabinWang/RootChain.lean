import JabinWang.InviscidRootOscillation

/-!
# Propagating a positive lower bound with increasing root orders

Take a chain of short segments in the unit ball. At each step the
current root can drop from one half to one quarter. Doubling its
order then restores the lower bound one half. A finite chain suffices
because the modulus of continuity is uniform in the order.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Morrey FirstOrder Filter Topology Metric

variable {d k m : ℕ} {p : Cell d → ℝ} {M c r : ℝ}

theorem step_in_ball {x y : Cell d} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : dist x y ≤ (m+1 : ℕ) * r) :
    ∃ z : Cell d, ‖z‖ ≤ 1 ∧ dist x z ≤ m * r ∧ dist z y ≤ r := by
  let a := 1 / ((m : ℝ)+1)
  let b := (m : ℝ) / ((m : ℝ)+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  let z := a • x + b • y
  refine ⟨z, mem_closedBall_zero_iff.mp ((convex_closedBall (0 : Cell d) 1)
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy) ha hb hab), ?_, ?_⟩
  · have he : x - z = b • (x-y) := by
      funext i
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(x i) * hab
    rw [dist_eq_norm_sub, he, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm_sub]
    refine (mul_le_mul_of_nonneg_left hxy hb).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one]
    unfold b
    field_simp
  have he : z - y = a • (x-y) := by
    funext i
    simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * hab
  rw [dist_eq_norm_sub, he, norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm_sub]
  refine (mul_le_mul_of_nonneg_left hxy ha).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one]
  unfold a
  field_simp

theorem CellLipschitz.anchor (h : CellLipschitz p) (hm : (∫ x, p x ∂torusVolume d) = 1) :
    ∃ x, ‖x‖ ≤ 1 ∧ 1/2 ≤ p x := by
  by_contra! ht
  have he := integral_mono_ae h.w11.integrable (integrable_const (1/2 : ℝ))
    ((ae_cell_norm_le d).mono fun x hx => (ht x hx).le)
  rw [hm] at he
  norm_num at he

theorem root_chain (h : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (hM : 0 ≤ M) (hs : ScoreGrowth (law p) (spatialScore p) M)
    (hk : oscillationFactor d * (11 ^ d * M) / 2 ^ k ≤ 1/4)
    {x : Cell d} (hx : ‖x‖ ≤ 1) (hp : 1/2 ≤ p x) (m : ℕ)
    {y : Cell d} (hy : ‖y‖ ≤ 1) (hxy : dist x y ≤ m * radius d k) :
    1/2 ≤ orderRoot ((d+1) * 2^m) (p y) := by
  induction m generalizing y with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, dist_le_zero] at hxy
    subst y
    simp only [pow_zero,mul_one]
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (orderRoot_pos _ _).le
    rw [orderRoot_pow (Nat.succ_pos d) (hc.trans_le (hl x))]
    exact (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero d)).trans hp
  | succ m ih =>
    obtain ⟨z,hz,hxz,hzy⟩ := step_in_ball hx hy hxy
    have ha := ih hz hxz
    have hh := root_oscillation h hc hl hM hs
      (Nat.le_mul_of_pos_right (d+1) (by positivity : 0 < 2^m)) hz hzy
    have he : 1/4 ≤ orderRoot ((d+1)*2^m) (p y) := by
      linarith only [ha, (abs_le.mp (hh.trans hk)).2]
    rw [show (d+1)*2^(m+1) = 2*((d+1)*2^m) by ring]
    apply le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by decide) (orderRoot_pos _ _).le
    rw [orderRoot_double]
    exact (show (1 / (2 : ℝ))^2 = 1 / 4 by norm_num).le.trans he

end JabinWang.Inviscid
