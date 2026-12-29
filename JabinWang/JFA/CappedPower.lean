import JabinWang.JFA.ShiftedMollifier

/-!
# Bounded approximations of positive real powers

Truncate the radius before taking the power. Both derivatives admit
bounds relative to the value with constants independent of the scale.
-/

namespace JabinWang.JFA
open Filter
open scoped Topology ContDiff
noncomputable section

variable {r k : ℝ} (n : ℕ)

def capPower (n : ℕ) (k r : ℝ) := (r / (1 + level n * r)) ^ k
def capFirst (n : ℕ) (k r : ℝ) := k * capPower n k r / (r * (1 + level n * r))
def capSecond (n : ℕ) (k r : ℝ) :=
  capFirst n k r * (k - 1 - 2 * level n * r) / (r * (1 + level n * r))

theorem capPower_pos (k : ℝ) (hr : 0 < r) : 0 < capPower n k r := by
  have := level_pos n
  unfold capPower
  positivity

theorem capPower_le (hk : 0 ≤ k) (hr : 0 < r) : capPower n k r ≤ r ^ k := by
  have := level_pos n
  exact Real.rpow_le_rpow (by positivity) (div_le_self hr.le
    (le_add_of_nonneg_right (by positivity))) hk

theorem capPower_bound (hk : 0 ≤ k) (hr : 0 < r) :
    capPower n k r ≤ (level n)⁻¹ ^ k := by
  have := level_pos n
  unfold capPower
  refine Real.rpow_le_rpow (by positivity) ?_ hk
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem capPower_limit (k : ℝ) (hr : 0 < r) :
    Tendsto (fun j => capPower j k r) atTop (𝓝 (r ^ k)) := by
  have hl : Tendsto (fun j => r / (1 + level j * r)) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).div
      ((level_limit.mul_const r).const_add 1) (by simp)
  exact hl.rpow_const (Or.inl hr.ne')

theorem capPower_derivative (k : ℝ) (hr : 0 < r) :
    HasDerivAt (capPower n k) (capFirst n k r) r := by
  have ha := level_pos n
  have h := hasDerivAt_id' r
  have hd : 0 < 1 + level n * r := by positivity
  have hp : 0 < r / (1 + level n * r) := by positivity
  have hu := (h.div ((h.const_mul (level n)).const_add 1) hd.ne').rpow_const (p := k)
    (Or.inl hp.ne')
  unfold capPower capFirst
  convert hu using 1
  simp only [Pi.div_apply]
  rw [Real.rpow_sub_one hp.ne']
  unfold capPower
  field_simp
  ring

theorem capFirst_derivative (k : ℝ) (hr : 0 < r) :
    HasDerivAt (capFirst n k) (capSecond n k r) r := by
  have ha := level_pos n
  have h := hasDerivAt_id' r
  have hd : 0 < r * (1 + level n * r) := by positivity
  have hu := ((capPower_derivative n k hr).const_mul k).div
    (h.mul ((h.const_mul (level n)).const_add 1)) hd.ne'
  unfold capFirst capSecond
  convert hu using 1
  simp only [Pi.mul_apply]
  unfold capFirst
  field_simp
  ring

theorem capFirst_bound (hk : 0 ≤ k) (hr : 0 < r) :
    |capFirst n k r| * r ≤ k * capPower n k r := by
  have := level_pos n
  have := capPower_pos n k hr
  unfold capFirst
  rw [abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine le_trans (b := k * capPower n k r * (r*1)) (by rw [mul_one]) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hr.le) (by positivity)

theorem capSecond_bound (hk : 0 ≤ k) (hr : 0 < r) :
    |capSecond n k r| * r ≤ (k + 2) * |capFirst n k r| := by
  have ha := level_pos n
  have h : |k - 1 - 2 * level n * r| ≤ (k + 2) * (1 + level n * r) := by
    rw [abs_le]
    have := mul_nonneg hk (mul_nonneg ha.le hr.le)
    constructor <;> linarith [mul_nonneg ha.le hr.le]
  rw [capSecond,abs_div,abs_mul,abs_of_pos (mul_pos hr (by positivity)),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    hr.le).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

theorem capPower_smooth (k : ℝ) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (fun x => capPower n k (f x)) := by
  have := level_pos n
  have h (x) : 0 < 1 + level n * f x := by have := hp x; positivity
  exact (hf.div (contDiff_const.add (contDiff_const.mul hf))
    (fun x => (h x).ne')).rpow contDiff_const (fun x => (div_pos (hp x) (h x)).ne')

theorem capFirst_smooth (k : ℝ) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (fun x => capFirst n k (f x)) := by
  have := level_pos n
  exact (contDiff_const.mul (capPower_smooth n k hf hp)).div
    (hf.mul (contDiff_const.add (contDiff_const.mul hf)))
    (fun x => by have := hp x; exact (show 0 < f x * (1+level n*f x) by positivity).ne')

end
end JabinWang.JFA
