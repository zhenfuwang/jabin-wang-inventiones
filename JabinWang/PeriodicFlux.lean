import JabinWang.PeriodicEquation

/-!
# Exact equation for a spatial convolution of a weak particle law
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

noncomputable def current (φ p : Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (a : Axis N d) :=
  convolve φ (p * b a)

noncomputable def forward (σ : ℝ) (p : Config N d → ℝ) (J : Axis N d → Config N d → ℝ)
    (x : Config N d) :=
  σ * jointLaplacian p x - divergence J x

theorem current_test (hf : JointPeriodicTest φ) (hi : Integrable p (base N d))
    (hb : ∀ a, JointPeriodicTest (b a)) (a : Axis N d) :
    JointPeriodicTest (current φ p b a) :=
  convolve_test hf ((hb a).weighted hi)

theorem forward_test {J : Axis N d → Config N d → ℝ} (σ : ℝ)
    (hp : JointPeriodicTest p) (hj : ∀ a, JointPeriodicTest (J a)) :
    JointPeriodicTest (forward σ p J) :=
  ((JointPeriodicTest.const _).mul (lap_test hp)).sub (divergence_test hj)

theorem lap_reflect (hf : JointPeriodicTest φ) (x : Config N d) :
    jointLaplacian (fun y => φ (x-y)) = fun y => jointLaplacian φ (x-y) := by
  have he (ψ : Config N d → ℝ) (a : Axis N d) :
      grad a (fun y => -ψ y) = fun y => -grad a ψ y := by
    funext y
    simp [grad, jointPartial]
  simp only [lap_sum, grad_reflect hf, he, fun a => grad_reflect (grad_test hf a),neg_neg]

theorem lap_convolve (hf : JointPeriodicTest φ) (hi : Integrable p (base N d)) :
    jointLaplacian (convolve φ p) = convolve (jointLaplacian φ) p := by
  funext x
  simp only [lap_sum, grad_convolve hf hi, fun a => grad_convolve (grad_test hf a) hi,
    convolve, Finset.mul_sum]
  exact (integral_finset_sum _ (fun a _ =>
    ((grad_test (grad_test hf a) a).reflect x).weighted hi)).symm

theorem drift_convolve (hf : JointPeriodicTest φ) (hi : Integrable p (base N d))
    (hb : ∀ a, JointPeriodicTest (b a)) (x : Config N d) :
    (∫ y, p y * transport b (fun z => φ (x-z)) y ∂base N d) =
      -divergence (current φ p b) x := by
  have ha (a) : Integrable (p * b a) (base N d) := (hb a).weighted hi
  have he (a) (y) : p y * (b a y * -grad a φ (x-y)) = -((p * b a) y * grad a φ (x-y)) := by
    dsimp only [Pi.mul_apply]
    ring
  simp only [transport, grad_reflect hf, Finset.mul_sum, he, Finset.sum_neg_distrib,
    integral_neg, divergence, current, fun a => grad_convolve hf (ha a)]
  rw [integral_finset_sum _ (fun a _ => ((grad_test hf a).reflect x).weighted (ha a))]
  rfl

theorem generator_convolve (hf : JointPeriodicTest φ) (hi : Integrable p (base N d))
    (hb : ∀ a, JointPeriodicTest (b a)) (σ : ℝ) (x : Config N d) :
    (∫ y, p y * generator b σ (fun z => φ (x-z)) y ∂base N d) =
      forward σ (convolve φ p) (current φ p b) x := by
  have hu := (lap_test hf).reflect x
  have hv := (transport_test hb (hf.reflect x)).weighted hi
  simp only [generator,lap_reflect hf,mul_add]
  rw [integral_add (((JointPeriodicTest.const σ).mul hu).weighted hi) hv,
    drift_convolve hf hi hb,forward,lap_convolve hf hi]
  simp only [convolve,sub_eq_add_neg,← integral_const_mul,mul_left_comm _ σ]

theorem Equation.derivative_convolve (h : Equation ρ b σ T)
    (hf : JointPeriodicTest φ) (ht : t ∈ Ioo 0 T) (x : Config N d) :
    HasDerivAt (fun s => convolve φ (ρ s) x)
      (forward σ (convolve φ (ρ t)) (current φ (ρ t) b) x) t := by
  rw [← generator_convolve hf (h.integrable (Ioo_subset_Icc_self ht)) h.smooth]
  exact h.derivative (hf.reflect x) ht

end PeriodicFlow

end JabinWang
