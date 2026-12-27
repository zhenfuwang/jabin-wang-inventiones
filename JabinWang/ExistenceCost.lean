import JabinWang.EntropyDual

/-!
# Scalar supports of entropy and Fisher information

A zero density will have zero derivative almost everywhere.
The formula for the action at zero is used only after establishing
this vacuum condition.
-/

namespace JabinWang.Existence

noncomputable def entropy (p : ℝ) := p * Real.log p - p + 1
noncomputable def action (p w : ℝ) := w ^ 2 / p

theorem entropy_support {p : ℝ} (hp : 0 ≤ p) (r : ℝ) :
    p * r + (1 - Real.exp r) ≤ entropy p := by
  have h := mul_le_entropy_exp hp r zero_lt_one
  simp only [Real.log_one, zero_sub, div_one] at h
  unfold entropy
  linarith only [h]

theorem entropy_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ entropy p := by
  simpa only [mul_zero, Real.exp_zero, sub_self, add_zero] using entropy_support hp 0

theorem entropy_eq {p : ℝ} (hp : 0 < p) :
    p * Real.log p + (1 - Real.exp (Real.log p)) = entropy p := by
  rw [Real.exp_log hp, entropy]
  ring

theorem entropy_mix {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    entropy (a * p + b * q) ≤ a * entropy p + b * entropy q := by
  have ht : 0 < a * p + b * q := by
    rcases ha.eq_or_lt with h | h
    · have he : b = 1 := by linarith
      simpa [← h, he] using hq
    exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb hq.le)
  rw [← entropy_eq ht]
  generalize Real.log (a * p + b * q) = r
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (entropy_support hp.le r) ha)
    (mul_le_mul_of_nonneg_left (entropy_support hq.le r) hb))
  linear_combination -(1 - Real.exp r) * hab

theorem action_nonneg {p : ℝ} (hp : 0 ≤ p) (w : ℝ) : 0 ≤ action p w :=
  div_nonneg (sq_nonneg _) hp

theorem action_support {p : ℝ} (hp : 0 < p) (w z : ℝ) :
    w * (2 * z) - p * z ^ 2 ≤ action p w := by
  rw [action, le_div_iff₀ hp]
  nlinarith only [sq_nonneg (w - p * z)]

theorem action_eq (p w : ℝ) :
    w * (2 * (w / p)) - p * (w / p) ^ 2 = action p w := by
  by_cases h : p = 0
  · simp [h, action]
  unfold action
  field_simp
  ring

theorem action_mix {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w v : ℝ) :
    action (a * p + b * q) (a * w + b * v) ≤ a * action p w + b * action q v := by
  rw [← action_eq (a * p + b * q)]
  generalize (a * w + b * v) / (a * p + b * q) = z
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (action_support hp w z) ha)
    (mul_le_mul_of_nonneg_left (action_support hq v z) hb))
  exact le_of_eq (by ring)

theorem abs_bound {p : ℝ} (hp : 0 < p) (w R : ℝ) :
    |w| * (2 * R) ≤ action p w + p * R ^ 2 := by
  simpa [action] using sub_le_iff_le_add.mp (action_support hp |w| R)

end JabinWang.Existence
