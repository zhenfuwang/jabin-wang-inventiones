import JabinWang.PeriodicAveraging

/-!
# Directional Fisher information in dual form
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {a : Axis N d} {A B δ : ℝ}

/-- A bound tested against scalar functions. For a density with a
weak derivative the sharp constant is the corresponding contribution
to the Fisher information. The expression is linear in the law. -/
def FisherBound (p : Config N d → ℝ) (a : Axis N d) (A : ℝ) : Prop :=
  ∀ g, JointPeriodicTest g →
    -2 * (∫ x, p x * grad a g x ∂base N d) - (∫ x, p x * g x ^ 2 ∂base N d) ≤ A

theorem FisherBound.nonneg (h : FisherBound p a A) : 0 ≤ A := by
  simpa [grad,jointPartial] using h _ (JointPeriodicTest.const 0)

theorem Averaging.test_grad (h : Averaging k) (hg : JointPeriodicTest g)
    (a : Axis N d) : grad a (convolve k g) = convolve k (grad a g) := by
  rw [grad_convolve h.test hg.integral]
  funext x
  have he := by_parts hg (h.test.reflect x) a
  simp only [grad_reflect h.test,mul_neg,integral_neg,neg_inj] at he
  exact he

theorem FisherBound.convolve (h : FisherBound p a A) (hk : Averaging k)
    (hi : Integrable p (base N d)) (hp : ∀ x, 0 ≤ p x) :
    FisherBound (PeriodicFlow.convolve k p) a A := by
  intro g hg
  have hv := convolve_test hk.test hg.integral
  have he := h _ hv
  rw [hk.test_grad hg] at he
  rw [hk.adjoint hi (grad_test hg a).integral,hk.adjoint hi (hg.pow 2).integral]
  refine le_trans (sub_le_sub_left ?_ _) he
  exact integral_mono ((hv.pow 2).weighted hi)
    ((convolve_test hk.test (hg.pow 2).integral).weighted hi) fun x =>
      mul_le_mul_of_nonneg_left (hk.square hg x) (hp x)

theorem FisherBound.add_const (h : FisherBound p a A) (hi : Integrable p (base N d))
    (hδ : 0 ≤ δ) : FisherBound (fun x => p x + δ) a A := by
  intro g hg
  have hz := by_parts (JointPeriodicTest.const (N := N) (d := d) δ) hg a
  have hz' : (∫ x, δ * grad a g x ∂base N d) = 0 := by
    simpa [grad,jointPartial] using hz
  simp only [add_mul]
  rw [integral_add ((grad_test hg a).weighted hi) ((grad_test hg a).integral.const_mul δ),
    integral_add ((hg.pow 2).weighted hi) ((hg.pow 2).integral.const_mul δ),hz',add_zero]
  exact le_trans (sub_le_sub_left (le_add_of_nonneg_right
    (integral_nonneg fun x => mul_nonneg hδ (sq_nonneg (g x)))) _) (h g hg)

theorem FisherBound.average (h : FisherBound p a A) (h' : FisherBound q a B)
    (hi : Integrable p (base N d)) (hj : Integrable q (base N d)) :
    FisherBound (fun x => (p x + q x)/2) a ((A+B)/2) := by
  intro g hg
  simp only [div_mul_eq_mul_div, add_mul, integral_div]
  rw [integral_add ((grad_test hg a).weighted hi) ((grad_test hg a).weighted hj),
    integral_add ((hg.pow 2).weighted hi) ((hg.pow 2).weighted hj)]
  linarith only [h g hg, h' g hg]

end PeriodicFlow

end JabinWang
