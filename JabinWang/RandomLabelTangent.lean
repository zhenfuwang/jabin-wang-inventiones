import JabinWang.RandomLabelPairing

/-!
# A one-site tangent bound for the log of the empirical density
-/

namespace JabinWang
namespace RandomLabel

open MeasureTheory Finset Real Filter
open scoped Topology ENNReal

noncomputable section

variable {X : Type*} {N : ℕ} {u : X → ℝ}

def remainder (N : ℕ) (s : ℝ) := s * log (1 + s / N)

def weight (N : ℕ) (s : ℝ) := s / (N + s)

theorem weight_bounds (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ weight N s ∧ weight N s ≤ 1 :=
  ⟨div_nonneg hs (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

theorem remainder_nonneg (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ remainder N s :=
  mul_nonneg hs (log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x - y) / y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  linarith

theorem remainder_bound (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    remainder N s ≤ s * log s + 1 := by
  rcases hs.eq_or_lt with rfl|h
  · simp [remainder]
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₁ := log_le_log (by positivity : 0 < 1 + s / N)
    (add_le_add_left (div_le_self h.le hn) 1)
  refine (mul_le_mul_of_nonneg_left (h₁.trans (log_tangent (by positivity) h)) h.le).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ h.ne']
  ring

theorem tangent (hN : 0 < N) {s r : ℝ} (hs : 0 ≤ s) (hl : s ≤ N * r) :
    s * log r ≤ remainder N s + N * (r * weight N s) -
      s * weight N s - N * weight N s := by
  rcases hs.eq_or_lt with rfl|h
  · simp [remainder,weight]
  have hn : 0 < (N:ℝ) := by positivity
  have hr : 0 < r := pos_of_mul_pos_right (h.trans_le hl) hn.le
  refine (mul_le_mul_of_nonneg_left (log_tangent hr (by positivity : 0 < 1 + s / N))
    h.le).trans_eq ?_
  unfold remainder weight
  field_simp
  ring

end

end RandomLabel

end JabinWang
