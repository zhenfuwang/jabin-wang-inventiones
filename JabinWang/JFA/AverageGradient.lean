import JabinWang.JFA.GradientEnergy

/-!
# Gradient and exponential estimates for finite mixtures
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {I E : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : I → E → ℝ} {x : E} {C L δ δ' : ℝ}

theorem average_gradient (hd : ∀ i, DifferentiableAt ℝ (p i) x) :
    ‖fderiv ℝ (fun y => 𝔼 i, p i y) x‖ ≤ 𝔼 i, ‖fderiv ℝ (p i) x‖ := by
  let a : ℝ := (Fintype.card I : ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have he : (fun y => 𝔼 i, p i y) = a • (fun y => ∑ i, p i y) := by
    funext y
    rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have hh := (HasFDerivAt.fun_sum (u := Finset.univ) (A := p)
    (fun i _ => (hd i).hasFDerivAt)).const_smul a
  rw [he,hh.fderiv,norm_smul,Real.norm_of_nonneg ha,Finset.expect_eq_sum_div_card,
    Finset.card_univ,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha

omit [NormedSpace ℝ E] in
theorem average_lip (h : ∀ i x y, dist (p i x) (p i y) ≤ L * dist x y) (x y : E) :
    dist (𝔼 i, p i x) (𝔼 i, p i y) ≤ L * dist x y := by
  rw [dist_eq_norm,← Finset.expect_sub_distrib,Finset.expect_eq_sum_div_card,
    norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [← Finset.expect_eq_sum_div_card]
  exact (Finset.expect_le_expect (g := fun _ => L * dist x y)
    fun i _ => by simpa [dist_eq_norm] using h i x y).trans (Fintype.expect_const _).le

theorem average_energy {q : E → ℝ} {r : I → ℝ}
    (hp : ∀ i, 0 ≤ p i x) (hz : ∀ i, p i x = 0 → r i = 0) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ y, 0 ≤ q y) (hx : q x = 𝔼 i, p i x) (hd : 0 < δ') (hb : δ' * C ≤ δ)
    (hg : ‖fderiv ℝ q x‖ ≤ (𝔼 i, r i) * C) :
    energy δ' q x ≤ 𝔼 i, expCost (p i x) (δ * r i) := by
  unfold energy
  rw [hx]
  refine expCost_mix hp (fun i h => by rw [hz i h,mul_zero]) (fun he => ?_) ?_
  · rw [zero_derivative hq (hx.trans he),norm_zero,mul_zero]
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left hg hd.le).trans ?_
  rw [mul_left_comm,mul_comm δ]
  exact mul_le_mul_of_nonneg_left hb (Finset.expect_nonneg fun i _ => hr i)


end
end JabinWang.JFA.Split
