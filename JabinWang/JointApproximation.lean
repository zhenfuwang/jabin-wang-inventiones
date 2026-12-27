import JabinWang.JointMollifier

/-!
# Uniform approximation of smooth tests and the drift commutator
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

theorem JointPeriodicTest.uniform (hf : JointPeriodicTest φ) : UniformContinuous φ := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have hu := (isCompact_Icc (a := (0 : Config N d)) (b := 1)).uniformContinuousAt_of_continuousAt
    (r := {z | dist z.1 z.2 < ε}) φ (fun _ _ => hf.1.continuous.continuousAt)
    (Metric.mem_uniformity_dist.mpr ⟨ε,hε,fun _ _ h => h⟩)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  let a := fun i j => ⌊x i j⌋
  let v := fun i j => (a i j : ℝ)
  have hx : x - v ∈ Icc (0 : Config N d) 1 :=
    ⟨fun _ _ => Int.fract_nonneg _, fun _ _ => (Int.fract_lt_one _).le⟩
  have he : dist (φ (x-v)) (φ (y-v)) < ε :=
    hd (show dist (x-v) (y-v) < δ by rwa [dist_sub_right]) hx
  rwa [(hf.2.1 a).sub_eq, (hf.2.1 a).sub_eq] at he

namespace PeriodicFlow

theorem close_of_bump (hf : JointPeriodicTest φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y, bump N d n (x-y) ≠ 0 → |φ x - φ y| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hf.uniform ε hε
  filter_upwards [(smallBump_tendsto (Cell d)).eventually (gt_mem_nhds hδ)] with n hn
  intro x y hxy
  obtain ⟨a,ha⟩ := bump_support n (x-y) hxy
  let v : Config N d := fun i j => (a i j : ℝ)
  have he : dist (x+v) y < δ := by
    rw [dist_eq_norm, add_sub_right_comm]
    exact ha.trans hn
  have he' := hd he
  rw [hf.2.1 a, Real.dist_eq] at he'
  exact he'.le

theorem convolve_approx (hf : JointPeriodicTest φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |convolve (bump N d n) φ x - φ x| ≤ ε := by
  filter_upwards [close_of_bump hf hε] with n hn
  intro x
  have hh := (bump_test N d n).reflect x
  have hi := hh.integral
  have he : (∫ y, φ x * bump N d n (x-y) ∂base N d) = φ x := by
    rw [integral_const_mul, bump_mass, mul_one]
  rw [convolve, ← he, ← integral_sub (hf.mul hh).integral (hi.const_mul _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) (ae_of_all _ fun y => ?_)).trans_eq
    (by rw [integral_const_mul,bump_mass,mul_one])
  dsimp only
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (bump_nonneg _ _), Real.norm_eq_abs, abs_sub_comm]
  by_cases hz : bump N d n (x-y) = 0
  · rw [hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hn x y hz) (bump_nonneg _ _)

/-- Positivity of the mollifier makes the flux commutator small relative
to the smoothed density, without any bound on the unsmoothed density. -/
theorem flux_error (hf : JointPeriodicTest φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Config N d → ℝ, Integrable p (base N d) → (∀ y, 0 ≤ p y) →
      ∀ x, |convolve (bump N d n) (p * φ) x - φ x * convolve (bump N d n) p x| ≤
        ε * convolve (bump N d n) p x := by
  filter_upwards [close_of_bump hf hε] with n hn
  intro p hi hp x
  have hh := (bump_test N d n).reflect x
  have hj := hh.weighted hi
  have hk : Integrable (p * φ) (base N d) := hf.weighted hi
  rw [convolve,convolve,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hh.weighted hk) (hj.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hj.const_mul ε) (ae_of_all _ fun y => ?_)
  dsimp only [Pi.mul_apply]
  rw [show p y * φ y * bump N d n (x-y) - φ x * (p y * bump N d n (x-y)) =
    (φ y - φ x) * (p y * bump N d n (x-y)) by ring]
  have hm := mul_nonneg (hp y) (bump_nonneg n (x-y))
  rw [norm_mul, Real.norm_of_nonneg hm, Real.norm_eq_abs, abs_sub_comm]
  by_cases hz : bump N d n (x-y) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (hn x y hz) hm

end PeriodicFlow

end JabinWang
