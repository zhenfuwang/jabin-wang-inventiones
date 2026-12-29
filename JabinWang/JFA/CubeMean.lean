import JabinWang.Entropy
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Finite velocity increments

The diffusion step averages over the vertices of a cube. Its covariance
matches the velocity Laplacian. The sub-Gaussian inequality below is
dimension-free and will give the full coefficient of the Fisher term.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {A J Y : Type*} [Fintype A]

theorem measurable_avg [MeasurableSpace Y] {f : A → Y → ℝ}
    (hf : ∀ a, Measurable (f a)) : Measurable fun y => 𝔼 a, f a y := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (Finset.measurable_fun_sum _ fun a _ => hf a).div_const _

theorem integrable_avg [MeasurableSpace Y] {m : Measure Y} {f : A → Y → ℝ}
    (hf : ∀ a, Integrable (f a) m) : Integrable (fun y => 𝔼 a, f a y) m := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (integrable_finset_sum _ fun a _ => hf a).div_const _

theorem integral_avg [MeasurableSpace Y] {m : Measure Y} {f : A → Y → ℝ}
    (hf : ∀ a, Integrable (f a) m) :
    (∫ y, 𝔼 a, f a y ∂m) = 𝔼 a, ∫ y, f a y ∂m := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finset_sum _ fun a _ => hf a]

theorem abs_avg (f : A → ℝ) : |𝔼 a, f a| ≤ 𝔼 a, |f a| := by
  simp only [Finset.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- One coordinate of a uniform cube vertex. -/
def coin (ω : J → Bool) (j : J) : ℝ := if ω j then 1 else -1

@[simp] theorem abs_coin (ω : J → Bool) (j : J) : |coin ω j| = 1 := by
  unfold coin
  split <;> simp

@[simp] theorem coin_sq (ω : J → Bool) (j : J) : coin ω j * coin ω j = 1 := by
  unfold coin
  split <;> simp

variable [Fintype J] [DecidableEq J]

private def flipAt (j : J) : (J → Bool) ≃ (J → Bool) :=
  let f := fun (ω : J → Bool) (k : J) => if k = j then !(ω k) else ω k
  have hf : Function.Involutive f := by
    intro ω
    funext k
    by_cases h : k = j <;> simp [f, h]
  ⟨f, f, hf, hf⟩

omit [Fintype J] in
private theorem flip_coin (ω : J → Bool) (j : J) :
    coin (flipAt j ω) j = -coin ω j := by
  cases h : ω j <;> simp [coin, flipAt, h]

private theorem odd_avg {f : (J → Bool) → ℝ} (j : J)
    (h : ∀ ω, f (flipAt j ω) = -f ω) : (𝔼 ω, f ω) = 0 := by
  rw [Finset.expect_eq_sum_div_card]
  have e := (flipAt j).sum_comp f
  simp_rw [h, Finset.sum_neg_distrib] at e
  rw [show ∑ ω, f ω = 0 by linarith, zero_div]

@[simp] theorem mean_coin (j : J) : (𝔼 ω, coin ω j) = 0 :=
  odd_avg j fun ω => flip_coin ω j

theorem covariance (j k : J) :
    (𝔼 ω, coin ω j * coin ω k) = if j = k then 1 else 0 := by
  split
  · subst k
    simp
  · rename_i h
    apply odd_avg j
    intro ω
    rw [flip_coin, neg_mul]
    simp [flipAt, coin, Ne.symm h]

theorem cube_mgf (u : J → ℝ) :
    (𝔼 ω, Real.exp (∑ j, coin ω j * u j)) = ∏ j, Real.cosh (u j) := by
  classical
  let g := fun (j : J) (b : Bool) => Real.exp ((if b then 1 else -1) * u j)
  have he (ω : J → Bool) : Real.exp (∑ j, coin ω j * u j) = ∏ j, g j (ω j) :=
    Real.exp_sum _ _
  simp_rw [Finset.expect_eq_sum_div_card, he, ← Fintype.prod_sum g, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.sum_bool, Real.cosh_eq,
    Finset.prod_div_distrib]
  simp [g]

theorem cube_mgf_le (u : J → ℝ) :
    (𝔼 ω, Real.exp (∑ j, coin ω j * u j)) ≤ Real.exp (∑ j, (u j)^2 / 2) := by
  rw [cube_mgf, Real.exp_sum]
  exact Finset.prod_le_prod (fun j _ => (Real.cosh_pos _).le)
    fun j _ => Real.cosh_le_exp_half_sq _

end
end JabinWang.JFA.Split
