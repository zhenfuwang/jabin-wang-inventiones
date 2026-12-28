import JabinWang.PeriodicEntropyUpper
import JabinWang.PeriodicEnergy

/-!
# Entropy derivative of a regularized continuity equation
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {a : Axis N d} {A B δ : ℝ}

variable {J : Axis N d → Config N d → ℝ} {ε : ℝ}

noncomputable def entropySlope (δ : ℝ) (p v : Config N d → ℝ) :=
  ∫ x, Real.log (p x + δ) * v x ∂base N d

theorem test_divergence (hp : JointPeriodicTest p) (hb : ∀ a, JointPeriodicTest (b a)) :
    (∫ x, p x * divergence b x ∂base N d) =
      -(∑ a, ∫ x, grad a p x * b a x ∂base N d) := by
  simp only [divergence,Finset.mul_sum]
  rw [integral_sum (fun a => hp.mul (grad_test (hb a) a)),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by_parts hp (hb a) a

noncomputable def floorScore (δ : ℝ) (q : Config N d → ℝ) :=
  score (fun x => q x + δ)

theorem grad_floor (q : Config N d → ℝ) (δ : ℝ) (a : Axis N d) :
    grad a (fun x => q x + δ) = grad a q := by
  funext x
  simp only [grad, jointPartial, fderiv_add_const]

theorem floor_times_score (hq : JointPeriodicTest q) (hpos : ∀ x, 0 < q x + δ)
    (a : Axis N d) (x) :
    (q x + δ) * floorScore δ q a x = grad a q x := by
  rw [← grad_floor q δ]
  exact times_score (hq.add (JointPeriodicTest.const δ)) hpos a x

theorem entropySlope_forward (hq : JointPeriodicTest q) (hpos : ∀ x, 0 < q x + δ)
    (hj : ∀ a, JointPeriodicTest (J a)) (σ : ℝ) :
    entropySlope δ q (forward σ q J) =
      (∑ a, ∫ x, floorScore δ q a x * J a x ∂base N d) -
      σ * (∑ a, ∫ x, (q x + δ) * floorScore δ q a x ^ 2 ∂base N d) := by
  have hl := log_test (hq.add (JointPeriodicTest.const δ)) hpos
  have hi := hl.mul (lap_test hq)
  have he (a : Axis N d) (x) :
      grad a (fun y => Real.log (q y + δ)) x * grad a q x =
        (q x + δ) * floorScore δ q a x ^ 2 := by
    rw [← floor_times_score hq hpos a x]
    change floorScore δ q a x * _ = _
    ring
  simp only [entropySlope, forward, mul_sub, mul_left_comm _ σ]
  rw [integral_sub (hi.integral.const_mul σ) (hl.mul (divergence_test hj)).integral,
    integral_const_mul,← divergence_gradient, test_divergence hl (grad_test hq),
    test_divergence hl hj]
  simp only [he]
  unfold floorScore score
  ring

end PeriodicFlow

end JabinWang
