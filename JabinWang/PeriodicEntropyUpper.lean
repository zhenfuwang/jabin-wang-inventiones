import JabinWang.PeriodicLogScore

/-!
# Entropy contraction with a strictly positive regularization
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {a : Axis N d} {A B δ : ℝ}

theorem Averaging.entropy_point (h : Averaging k) (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable p (base N d))
    (he : Integrable (fun x => entropy (p x)) (base N d)) (hδ : 0 < δ) (x : Config N d) :
    entropy (convolve k p x + δ) ≤
      convolve k (fun y => entropy (p y)) x + δ * (convolve k p x + δ - 1) := by
  let r := convolve k p x + δ
  have hr : 0 < r := add_pos_of_nonneg_of_pos (convolve_nonneg h.positive hp x) hδ
  have hk := h.test.reflect x
  have hj : Integrable (fun y => p y * k (x-y) * Real.log r + (1-r) * k (x-y))
      (base N d) := ((hk.weighted hi).mul_const (Real.log r)).add (hk.integral.const_mul (1-r))
  have hu := integral_mono hj (hk.weighted he) (fun y => by
    have hs := mul_le_mul_of_nonneg_right (entropy_support (hp y) (Real.log r))
      (h.positive (x-y))
    rw [Real.exp_log hr] at hs
    dsimp only
    linarith only [hs])
  rw [integral_add ((hk.weighted hi).mul_const (Real.log r)) (hk.integral.const_mul (1-r)),
    integral_mul_const,integral_const_mul,h.mass] at hu
  change convolve k p x * Real.log r + (1-r)*1 ≤ convolve k (fun y => entropy (p y)) x at hu
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hδ.le
  rw [entropy]
  unfold r at *
  linarith only [hh, hu]

theorem Averaging.entropy_upper (h : Averaging k) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂base N d) = 1)
    (he : Integrable (fun x => entropy (p x)) (base N d)) (hδ : 0 < δ) :
    entropyIntegral (fun x => convolve k p x + δ) ≤ entropyIntegral p + δ^2 := by
  have hi := integrable_of_integral_eq_one hm
  have hu := (convolve_test h.test hi).add (JointPeriodicTest.const δ)
  have hv := (hu.sub (JointPeriodicTest.const 1)).integral.const_mul δ
  have hc := (convolve_test h.test he).integral
  have hl := (entropy_test hu fun x => add_pos_of_nonneg_of_pos
    (convolve_nonneg h.positive hp x) hδ).integral
  have hj : Integrable (fun x => convolve k (fun y => entropy (p y)) x +
      δ * (convolve k p x + δ - 1)) (base N d) := hc.add hv
  refine le_trans (integral_mono hl hj (h.entropy_point hp hi he hδ)) ?_
  rw [integral_add hc hv, integral_const_mul, integral_sub hu.integral (integrable_const 1),
    integral_add (convolve_test h.test hi).integral (integrable_const δ),
    h.conserve he,h.conserve hi,hm]
  simp [entropyIntegral,sq]

end PeriodicFlow

end JabinWang
