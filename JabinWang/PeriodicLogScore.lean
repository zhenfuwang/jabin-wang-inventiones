import JabinWang.PeriodicFisherDual
import JabinWang.ExistenceCost

/-!
# Logarithmic derivatives of positive smooth joint densities
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {a : Axis N d} {A B δ : ℝ}

/-- Logarithmic derivative in a single particle coordinate. -/
noncomputable def score (p : Config N d → ℝ) (a : Axis N d) :=
  grad a (fun x => Real.log (p x))

theorem log_test (hg : JointPeriodicTest g) (hp : ∀ x, 0 < g x) :
    JointPeriodicTest (fun x => Real.log (g x)) :=
  joint_of_periodic (hg.1.log fun x => (hp x).ne')
    (fun b x => congrArg Real.log (hg.2.1 b x))

theorem score_test (hg : JointPeriodicTest g) (hp : ∀ x, 0 < g x) (a : Axis N d) :
    JointPeriodicTest (score g a) := grad_test (log_test hg hp) a

theorem score_eq (hg : JointPeriodicTest g) (hp : ∀ x, 0 < g x) (a : Axis N d) (x) :
    score g a x = grad a g x / g x := by
  unfold score grad jointPartial
  rw [fderiv.log (hg.1.differentiable (by simp) x) (hp x).ne',
    ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem times_score (hg : JointPeriodicTest g) (hp : ∀ x, 0 < g x) (a : Axis N d) (x) :
    g x * score g a x = grad a g x := by
  rw [score_eq hg hp, mul_div_cancel₀ _ (hp x).ne']

theorem FisherBound.score_le (h : FisherBound g a A) (hg : JointPeriodicTest g)
    (hp : ∀ x, 0 < g x) : (∫ x, g x * score g a x ^ 2 ∂base N d) ≤ A := by
  have hh := score_test hg hp a
  have he := h _ hh
  rw [by_parts hg hh] at he
  have ht (x) : grad a g x * score g a x = g x * score g a x ^ 2 := by
    rw [← times_score hg hp, mul_assoc,sq]
  simp only [ht] at he
  linarith only [he]

noncomputable def entropyIntegral (p : Config N d → ℝ) :=
  ∫ x, Existence.entropy (p x) ∂base N d

theorem entropy_nonnegative (hp : ∀ x, 0 ≤ p x) : 0 ≤ entropyIntegral p :=
  integral_nonneg fun x => Existence.entropy_nonneg (hp x)

theorem entropy_test (hg : JointPeriodicTest g) (hp : ∀ x, 0 < g x) :
    JointPeriodicTest (fun x => Existence.entropy (g x)) :=
  ((hg.mul (log_test hg hp)).sub hg).add (JointPeriodicTest.const 1)

theorem entropyIntegral_eq (hm : (∫ x, p x ∂base N d) = 1)
    (hi : Integrable (fun x => p x * Real.log (p x)) (base N d)) :
    entropyIntegral p = logPairing (base N d) p p := by
  have hv := integrable_of_integral_eq_one hm
  rw [entropyIntegral]
  simp only [Existence.entropy]
  rw [integral_add (hi.sub' hv) (integrable_const 1), integral_sub hi hv, hm]
  simp [logPairing]

end PeriodicFlow

end JabinWang
