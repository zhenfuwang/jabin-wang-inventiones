import JabinWang.JFA.CubeTransport
import JabinWang.ExistenceCost

/-!
# Boltzmann entropy along one splitting step

The variance is twice the product of the time step and the diffusivity.
Both zero and positive diffusivities are allowed. There is no additive
error in the entropy inequality.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} {p : Y → ℝ}
    [Fintype J] [DecidableEq J] (S : (J → Bool) → Shuffle m)

def boltz (p : Y → ℝ) (y : Y) := p y * Real.log (p y)
def H (m : Measure Y) (p : Y → ℝ) := ∫ y, boltz p y ∂m
def cost (p : Y → ℝ) (w : J → Y → ℝ) (y : Y) := ∑ j, action (p y) (w j y)

theorem boltz_measurable (hp : Measurable p) : Measurable (boltz p) := hp.mul hp.log

omit [DecidableEq J] [MeasurableSpace Y] in
theorem cost_nonneg (hp : ∀ y, 0 ≤ p y) (w : J → Y → ℝ) (y : Y) :
    0 ≤ cost p w y := Finset.sum_nonneg fun _ _ => action_nonneg (hp y) _

theorem step_gap (hp : Density m p) (r : ℝ) (y : Y) :
    boltz (advance S p) y + r^2 / 2 * cost (advance S p) (current S r p) y ≤
      advance S (boltz p) y := by
  refine le_trans ?_ (cube_dissipation (p := fun ω => p ((S ω).back y)) fun ω => hp.nonneg _)
  apply add_le_add le_rfl
  rw [cost,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hr : r = 0
  · rw [hr, zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul]
    exact div_nonneg (div_nonneg (sq_nonneg _) ((density S hp).nonneg y)) (by norm_num)
  unfold action current
  rw [div_pow, neg_sq]
  change _ ≤ _ / advance S p y / 2
  rw [div_right_comm _ (r^2), ← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
  apply le_of_eq
  field_simp

theorem advance_entropy (hp : Density m p) (hi : Integrable (boltz p) m) :
    Integrable (boltz (advance S p)) m := by
  have hf : Integrable (advance S (boltz p)) m :=
    integrable_avg (f := fun ω y => boltz p ((S ω).back y))
      fun ω => (S ω).inverse.integrable_comp_of_integrable hi
  have hq := density S hp
  let C := Real.log (Fintype.card (J → Bool))
  refine (hf.abs.add (hq.integrable.mul_const C).abs).mono'
    (boltz_measurable hq.measurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h1 : boltz (advance S p) y ≤ advance S (boltz p) y := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,add_zero] using step_gap S hp 0 y
  have h2 : advance S (boltz p) y ≤ boltz (advance S p) y + advance S p y * C :=
    gap_upper (p := fun ω => p ((S ω).back y)) fun ω => hp.nonneg _
  change ‖boltz (advance S p) y‖ ≤ |advance S (boltz p) y| + |advance S p y * C|
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [h1,h2,le_abs_self (advance S (boltz p) y),
    neg_le_abs (advance S (boltz p) y),le_abs_self (advance S p y * C),abs_nonneg (advance S p y * C)]

theorem action_integrable (hp : Density m p) (r : ℝ) (j : J) :
    Integrable (fun y => action (advance S p y) (current S r p j y)) m := by
  have hq := density S hp
  refine (hq.integrable.div_const (|r|^2)).mono'
    (((measurable_current S hp r j).pow_const 2).div hq.measurable).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (action_nonneg (hq.nonneg y) _), action, ← sq_abs]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (current_le S hp r j y) 2)
    (hq.nonneg y)).trans ?_
  rw [div_pow, div_right_comm]
  exact div_le_div_of_nonneg_right (by
    rcases (hq.nonneg y).eq_or_lt with hy|hy
    · change _ / advance S p y ≤ advance S p y
      simp [← hy]
    rw [div_le_iff₀ hy, sq]) (sq_nonneg _)

theorem cost_integrable (hp : Density m p) (r : ℝ) :
    Integrable (cost (advance S p) (current S r p)) m :=
  integrable_finset_sum _ fun j _ => action_integrable S hp r j

theorem step_entropy (hp : Density m p) (hi : Integrable (boltz p) m) (r : ℝ) :
    H m (advance S p) + r^2 / 2 * (∫ y, cost (advance S p) (current S r p) y ∂m) ≤ H m p := by
  have hf (ω) : Integrable (fun y => boltz p ((S ω).back y)) m :=
    (S ω).inverse.integrable_comp_of_integrable hi
  have h := integral_mono ((advance_entropy S hp hi).add
    ((cost_integrable S hp r).const_mul (r^2 / 2))) (integrable_avg hf) (step_gap S hp r)
  simp only [Pi.add_apply] at h
  rw [integral_add (advance_entropy S hp hi) ((cost_integrable S hp r).const_mul _),
    integral_const_mul, integral_avg hf] at h
  simp only [fun ω => (S ω).pull (boltz_measurable hp.measurable), Fintype.expect_const] at h
  exact h

/-- Pair a signed current with a bounded test by evaluating the forward steps. -/
theorem current_integral (hp : Density m p) (r : ℝ) (j : J) {g : Y → ℝ}
    (hg : Measurable g) (hi : ∀ ω, Integrable (fun y => p y * g ((S ω).fwd y)) m) :
    (∫ y, current S r p j y * g y ∂m) =
      -(∫ y, p y * ((𝔼 ω, coin ω j * g ((S ω).fwd y)) / r) ∂m) := by
  let u := fun ω y => p ((S ω).back y) * g y * coin ω j
  let v := fun ω y => p y * g ((S ω).fwd y) * coin ω j
  have hu ω : Integrable (u ω) m := (((S ω).weighted hp.measurable hg).mpr (hi ω)).mul_const _
  have hv ω : Integrable (v ω) m := (hi ω).mul_const _
  have he (y) : current S r p j y * g y = -(𝔼 ω, u ω y) / r := by
    rw [current, signedMean,div_mul_eq_mul_div, neg_mul,Finset.expect_mul]
    simp only [u, mul_right_comm _ (coin _ j) (g y)]
  have hf (y) : p y * ((𝔼 ω, coin ω j * g ((S ω).fwd y)) / r) = (𝔼 ω, v ω y) / r := by
    rw [← mul_div_assoc, Finset.mul_expect]
    simp only [v, mul_comm (coin _ j), mul_assoc]
  simp_rw [he, hf, integral_div, integral_neg, neg_div, integral_avg hu, integral_avg hv]
  congr 2
  apply Finset.expect_congr rfl
  intro ω _
  unfold u v
  rw [integral_mul_const,integral_mul_const, (S ω).change hp.measurable hg]

end
end JabinWang.JFA.Split
