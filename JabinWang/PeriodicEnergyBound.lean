import JabinWang.PeriodicEnergy

/-!
# The drift divergence and the positive diffusion control the square integral
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {J : Axis N d → Config N d → ℝ} {δ : ℝ}

noncomputable def factor (N d : ℕ) (σ δ : ℝ) :=
  (Fintype.card (Axis N d) : ℝ) * (δ^2 / σ)

theorem factor_nonneg (N d : ℕ) (hσ : 0 < σ) (δ : ℝ) : 0 ≤ factor N d σ δ := by
  unfold factor
  positivity

theorem factor_small (N d : ℕ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ factor N d σ δ ≤ ε := by
  have hc : Continuous (factor N d σ) := by unfold factor; fun_prop
  have hz : factor N d σ 0 < ε := by simpa [factor]
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), factor N d σ δ < ε :=
    (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds hz))
  obtain ⟨δ,hd,hδ⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact ⟨δ,hd,hδ.le⟩

private theorem residual_point {a b g u R : ℝ} (hσ : 0 < σ) (he : |a-b*u| ≤ δ * R) :
    2*g*(a-σ*g) ≤ 2*g*(b*u) + δ^2 / σ * R^2 := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at ha
  field_simp
  nlinarith only [ha,sq_nonneg (a-b*u-σ*g),sq_nonneg (σ*g)]

theorem transport_bound (hp : JointPeriodicTest p) (hb : ∀ a, JointPeriodicTest (b a))
    (hr : ∀ x, -r ≤ divergence b x) :
    (∫ x, ∑ a, 2 * grad a p x * (b a x * p x) ∂base N d) ≤ r * normSq p := by
  rw [slope_transport hp hb,normSq, ← integral_neg, ← integral_const_mul]
  refine integral_mono (((hp.pow 2).mul (divergence_test hb)).integral.neg)
    ((hp.pow 2).integral.const_mul _) fun x => ?_
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (hr x) (sq_nonneg (p x))]

/-- The error envelope q may be a smoothed density or a sum of two
densities. No lower bound on p and no sign condition on p is used. -/
theorem forward_bound (hσ : 0 < σ) (hb : ∀ a, JointPeriodicTest (b a))
    (hr : ∀ x, -r ≤ divergence b x)
    (hp : JointPeriodicTest p) (hj : ∀ a, JointPeriodicTest (J a))
    (hq : JointPeriodicTest q) (he : ∀ a x, |J a x - b a x * p x| ≤ δ * q x) :
    slope p (forward σ p J) ≤ r * normSq p + factor N d σ δ * normSq q := by
  rw [slope_forward hp hj]
  have hl (a) := ((JointPeriodicTest.const 2).mul (grad_test hp a)).mul
    ((hj a).sub ((JointPeriodicTest.const σ).mul (grad_test hp a)))
  have hg (a) := ((JointPeriodicTest.const 2).mul (grad_test hp a)).mul ((hb a).mul hp)
  refine le_trans ?_ (add_le_add (transport_bound hp hb hr) le_rfl)
  unfold normSq
  rw [← integral_const_mul, ← integral_add (JointPeriodicTest.sum hg).integral
    ((hq.pow 2).integral.const_mul _)]
  refine integral_mono (JointPeriodicTest.sum hl).integral
    ((JointPeriodicTest.sum hg).integral.add ((hq.pow 2).integral.const_mul _)) fun x => ?_
  dsimp only
  have hu := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    residual_point (g := grad a p x) hσ (he a x)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at hu
  exact hu

end PeriodicFlow

end JabinWang
