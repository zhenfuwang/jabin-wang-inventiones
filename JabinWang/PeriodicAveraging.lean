import JabinWang.JointMollifier
import JabinWang.ConfigurationShift
import JabinWang.YoungSquare

/-!
# Entropy and Fisher tests against a symmetric averaging kernel
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

/-- A smooth symmetric Markov kernel on the configuration torus.
It can average entire coordinates, with no small-support requirement. -/
structure Averaging (k : Config N d → ℝ) : Prop where
  test : JointPeriodicTest k
  positive : ∀ x, 0 ≤ k x
  even : ∀ x, k (-x) = k x
  normalized : (∫ x, k x ∂base N d) = 1

namespace Averaging

variable (h : Averaging k)
include h

theorem mass (x : Config N d) : (∫ y, k (x-y) ∂base N d) = 1 := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    ((h.test.integral_shift (-x)).trans h.normalized)
  dsimp only
  rw [← h.even (x-y),neg_sub,sub_eq_add_neg]

theorem uniform : convolve k (fun _ => 1) = fun _ => 1 := by
  funext x
  simp only [convolve,one_mul,h.mass]

theorem adjoint (hi : Integrable p (base N d)) (hv : Integrable g (base N d)) :
    (∫ x, convolve k p x * g x ∂base N d) = ∫ y, p y * convolve k g y ∂base N d := by
  obtain ⟨C,hC⟩ := h.test.2.2
  have hm : Measurable (fun z : Config N d × Config N d => k (z.1 - z.2)) :=
    h.test.1.continuous.measurable.comp (measurable_fst.sub measurable_snd)
  have ht : Integrable (fun z : Config N d × Config N d => p z.2 * k (z.1 - z.2) * g z.1)
      ((base N d).prod (base N d)) := by
    refine ((hv.mul_prod hi).bdd_mul hm.aestronglyMeasurable
      ⟨C,fun _ => (Real.norm_eq_abs _).trans_le (hC _)⟩).congr (ae_of_all _ fun z => ?_)
    dsimp only
    ring
  simp only [convolve, ← integral_mul_const, ← integral_const_mul]
  refine (integral_integral_swap ht).trans (integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => ?_)))
  dsimp only
  rw [← h.even (x-y),neg_sub]
  ring

theorem conserve (hi : Integrable p (base N d)) :
    (∫ x, convolve k p x ∂base N d) = ∫ x, p x ∂base N d := by
  simpa only [h.uniform,mul_one] using h.adjoint hi (integrable_const 1)

theorem square (hg : JointPeriodicTest g) (x : Config N d) :
    convolve k g x ^ 2 ≤ convolve k (fun y => g y ^ 2) x := by
  have hk := h.test.reflect x
  have he := weighted_square (μ := base N d) (k := fun y => k (x-y)) (g := g)
    hk.integral (by simpa only [abs_of_nonneg (h.positive _)] using (hk.mul (hg.pow 2)).integral)
  simp only [h.mass,one_mul,abs_of_nonneg (h.positive _)] at he
  simpa only [convolve, mul_comm (k (x-_))] using he

end Averaging

theorem bump_averaging (N d n : ℕ) : Averaging (bump N d n) :=
  ⟨bump_test N d n,bump_nonneg n,bump_even n,by
    simpa only [sub_zero] using bump_mass' (N := N) (d := d) n 0⟩

/-- It suffices for the test to oscillate little on the support of
the averaging kernel, which may extend along a subtorus. -/
theorem Averaging.approx (hk : Averaging k) (hf : JointPeriodicTest φ) {ε : ℝ}
    (hn : ∀ x y, k (x-y) ≠ 0 → |φ x - φ y| ≤ ε) (x : Config N d) :
    |convolve k φ x - φ x| ≤ ε := by
  have hh := hk.test.reflect x
  have hi := hh.integral
  have he : (∫ y, φ x * k (x-y) ∂base N d) = φ x := by
    rw [integral_const_mul, hk.mass, mul_one]
  rw [convolve, ← he, ← integral_sub (hf.mul hh).integral (hi.const_mul _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) (ae_of_all _ fun y => ?_)).trans_eq
    (by rw [integral_const_mul,hk.mass,mul_one])
  dsimp only
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hk.positive _), Real.norm_eq_abs, abs_sub_comm]
  by_cases hz : k (x-y) = 0
  · rw [hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hn x y hz) (hk.positive _)

theorem Averaging.flux (hk : Averaging k) (hf : JointPeriodicTest φ) {ε : ℝ}
    (hn : ∀ x y, k (x-y) ≠ 0 → |φ x - φ y| ≤ ε)
    (hi : Integrable p (base N d)) (hp : ∀ y, 0 ≤ p y) (x : Config N d) :
    |convolve k (p * φ) x - φ x * convolve k p x| ≤ ε * convolve k p x := by
  have hh := hk.test.reflect x
  have hj := hh.weighted hi
  have hprod : Integrable (p * φ) (base N d) := hf.weighted hi
  rw [convolve,convolve,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hh.weighted hprod) (hj.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hj.const_mul ε) (ae_of_all _ fun y => ?_)
  dsimp only [Pi.mul_apply]
  rw [show p y * φ y * k (x-y) - φ x * (p y * k (x-y)) =
    (φ y - φ x) * (p y * k (x-y)) by ring]
  have hm := mul_nonneg (hp y) (hk.positive (x-y))
  rw [norm_mul, Real.norm_of_nonneg hm, Real.norm_eq_abs, abs_sub_comm]
  by_cases hz : k (x-y) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (hn x y hz) hm

end PeriodicFlow

end JabinWang
