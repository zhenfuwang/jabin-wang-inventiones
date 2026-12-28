import JabinWang.PeriodicReverseTest

/-!
# Convolution of entropy tests and the error at a positive floor
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

theorem exp_test (hf : JointPeriodicTest φ) : JointPeriodicTest (fun x => Real.exp (φ x)) :=
  joint_of_periodic hf.1.exp fun a x => congrArg Real.exp (hf.2.1 a x)

theorem Averaging.exp (hk : Averaging k) (hf : JointPeriodicTest φ) (x : Config N d) :
    Real.exp (convolve k φ x) ≤ convolve k (fun y => Real.exp (φ y)) x := by
  let c := convolve k φ x
  have hh := hk.test.reflect x
  have hi := (hf.mul hh).integral
  have hj := hh.integral.const_mul (1-c)
  have hu := integral_mono ((hi.add hj).const_mul (Real.exp c)) ((exp_test hf).mul hh).integral
    (fun y => by
      have ha := Real.add_one_le_exp (φ y - c)
      rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos c)] at ha
      simp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_right ha (hk.positive (x-y))])
  rw [integral_const_mul] at hu
  simp only [Pi.add_apply] at hu
  rw [integral_add hi hj,integral_const_mul,hk.mass,mul_one] at hu
  change Real.exp c * (c + (1-c)) ≤ _ at hu
  rw [show c+(1-c) = 1 by ring,mul_one] at hu
  exact hu

theorem Averaging.dual (hk : Averaging k) (hi : Integrable p (base N d))
    (hf : JointPeriodicTest φ) :
    entropyTest (base N d) (convolve k p) (fun _ => 1) φ ≤
      entropyTest (base N d) p (fun _ => 1) (convolve k φ) := by
  simp only [entropyTest,one_mul,hk.adjoint hi hf.integral]
  have hu := integral_mono (exp_test (convolve_test hk.test hf.integral)).integral
    (convolve_test hk.test (exp_test hf).integral).integral (hk.exp hf)
  rw [hk.conserve (exp_test hf).integral] at hu
  exact sub_le_sub_left hu _

/-- The logarithm at a positive floor loses at most the square of the
floor in the dual formula, uniformly in the size of the density. -/
theorem floor_dual (hf : JointPeriodicTest p) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂base N d) = 1) {δ : ℝ} (hδ : 0 < δ) :
    entropyIntegral (fun x => p x + δ) ≤
      entropyTest (base N d) p (fun _ => 1) (fun x => Real.log (p x + δ)) + δ^2 := by
  have hv := hf.add (JointPeriodicTest.const δ)
  have hpos (x) := add_pos_of_nonneg_of_pos (hp x) hδ
  have hg := log_test hv hpos
  have hc : (∫ x, p x + δ ∂base N d) = 1 + δ := by
    rw [integral_add hf.integral (integrable_const δ),hm]
    simp
  have hs := integral_mono hg.integral (hv.sub (JointPeriodicTest.const 1)).integral
    (fun x => Real.log_le_sub_one_of_pos (hpos x))
  rw [integral_sub hv.integral (integrable_const 1),hc] at hs
  have hu : (∫ _x, (1:ℝ) ∂base N d) = 1 := by simp
  rw [hu] at hs
  simp only [entropyIntegral,entropyTest,one_mul,Real.exp_log (hpos _),entropy]
  rw [integral_add ((hv.mul hg).integral.sub' hv.integral) (integrable_const 1),
    integral_sub (hv.mul hg).integral hv.integral,hc,hu]
  simp only [add_mul]
  rw [integral_add (hf.mul hg).integral (hg.integral.const_mul δ),integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hs hδ.le]

theorem Averaging.terminal_upper (hk : Averaging k)
    (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ, JointPeriodicTest φ ∧
      entropyIntegral (fun x => convolve k p x + δ) ≤
        entropyTest (base N d) p (fun _ => 1) (convolve k φ) + δ^2 := by
  have hi := integrable_of_integral_eq_one hm
  have hu := convolve_test hk.test hi
  have hv := convolve_nonneg hk.positive hp
  have hg := log_test (hu.add (JointPeriodicTest.const δ))
    (fun x => add_pos_of_nonneg_of_pos (hv x) hδ)
  exact ⟨_,hg,(floor_dual hu hv ((hk.conserve hi).trans hm) hδ).trans
    (add_le_add (hk.dual hi hg) le_rfl)⟩

end PeriodicFlow

end JabinWang
