import JabinWang.QuadraticChaos

/-!
# Particle diffusion approaching one from below

The squared error is exactly 1/(4N). The error itself cannot be
bounded by B/N, even after discarding any finite number of terms.
-/

namespace JabinWang.Checks
open Filter
open scoped Topology

noncomputable def belowDiffusion (N : ℕ) : ℝ := 1 - Real.sqrt (1 / N) / 2

theorem belowDiffusion_range {N : ℕ} (hN : 0 < N) :
    1 / 2 ≤ belowDiffusion N ∧ belowDiffusion N < 1 := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : Real.sqrt (1 / (N : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by simpa using div_le_self zero_le_one hn⟩
  have hp : 0 < Real.sqrt (1 / (N : ℝ)) := by positivity
  unfold belowDiffusion
  constructor <;> linarith

theorem belowDiffusion_square (N : ℕ) : (1 - belowDiffusion N) ^ 2 = 1 / 4 / N := by
  rw [belowDiffusion, sub_sub_cancel, div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem belowDiffusion_tendsto : Tendsto belowDiffusion atTop (𝓝 1) := by
  have hn : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Real.sqrt_zero, zero_div, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hn.sqrt.div_const 2)

theorem belowDiffusion_not_inverse (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B / (N : ℝ) < |1 - belowDiffusion N| := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 * B ^ 2))]
    with N hn
  have hp : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hn
  apply lt_of_not_ge
  intro h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, belowDiffusion_square, div_pow] at hh
  field_simp at hh
  linarith

end JabinWang.Checks
