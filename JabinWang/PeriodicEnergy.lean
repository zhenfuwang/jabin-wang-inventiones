import JabinWang.PeriodicRegularization

/-!
# Integration by parts in the time derivative of the square integral
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

theorem integral_sum {ι : Type*} [Fintype ι] {f : ι → Config N d → ℝ}
    (hf : ∀ i, JointPeriodicTest (f i)) :
    (∫ x, ∑ i, f i x ∂base N d) = ∑ i, ∫ x, f i x ∂base N d :=
  integral_finset_sum _ (fun i _ => (hf i).integral)

theorem slope_div (hp : JointPeriodicTest p) (hb : ∀ a, JointPeriodicTest (b a)) :
    slope p (divergence b) = -(∫ x, ∑ a, 2 * grad a p x * b a x ∂base N d) := by
  have ht (a) := ((JointPeriodicTest.const 2).mul hp).mul (grad_test (hb a) a)
  have hu (a) := ((JointPeriodicTest.const 2).mul (grad_test hp a)).mul (hb a)
  unfold slope divergence
  simp only [Finset.mul_sum]
  rw [integral_sum ht, integral_sum hu, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, integral_const_mul, by_parts hp (hb a) a, mul_neg]

theorem divergence_gradient (p : Config N d → ℝ) :
    divergence (fun a => grad a p) = jointLaplacian p := (lap_sum p).symm

variable {J : Axis N d → Config N d → ℝ}

theorem slope_forward (hp : JointPeriodicTest p) (hj : ∀ a, JointPeriodicTest (J a)) (σ : ℝ) :
    slope p (forward σ p J) =
      ∫ x, ∑ a, 2 * grad a p x * (J a x - σ * grad a p x) ∂base N d := by
  have hd : slope p (forward σ p J) = σ * slope p (jointLaplacian p) - slope p (divergence J) := by
    have hu := ((JointPeriodicTest.const 2).mul hp).mul (lap_test hp)
    have hv := ((JointPeriodicTest.const 2).mul hp).mul (divergence_test hj)
    unfold slope forward
    simp only [mul_sub, mul_left_comm _ σ, integral_sub (hu.integral.const_mul σ) hv.integral,
      integral_const_mul]
  rw [hd, ← divergence_gradient p, slope_div hp (grad_test hp), slope_div hp hj]
  have hl (a) := ((JointPeriodicTest.const 2).mul (grad_test hp a)).mul (grad_test hp a)
  have hr (a) := ((JointPeriodicTest.const 2).mul (grad_test hp a)).mul (hj a)
  rw [show σ * -(∫ x, ∑ a, 2 * grad a p x * grad a p x ∂base N d) -
      -(∫ x, ∑ a, 2 * grad a p x * J a x ∂base N d) =
      (∫ x, ∑ a, 2 * grad a p x * J a x ∂base N d) -
      σ * (∫ x, ∑ a, 2 * grad a p x * grad a p x ∂base N d) by ring,
    ← integral_const_mul, ← integral_sub (JointPeriodicTest.sum hr).integral
      ((JointPeriodicTest.sum hl).integral.const_mul σ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem slope_transport (hp : JointPeriodicTest p) (hb : ∀ a, JointPeriodicTest (b a)) :
    (∫ x, ∑ a, 2 * grad a p x * (b a x * p x) ∂base N d) =
      -(∫ x, p x ^ 2 * divergence b x ∂base N d) := by
  have hl (a) := ((JointPeriodicTest.const 2).mul (grad_test hp a)).mul ((hb a).mul hp)
  have hr (a) := (hp.pow 2).mul (grad_test (hb a) a)
  unfold divergence
  simp only [Finset.mul_sum]
  rw [integral_sum hl, integral_sum hr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [by_parts (hp.pow 2) (hb a) a,neg_neg,grad_square hp]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)

end PeriodicFlow

end JabinWang
