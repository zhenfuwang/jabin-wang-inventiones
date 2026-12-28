import JabinWang.PeriodicAveraging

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
  exact (bump_averaging N d n).approx hf hn x

/-- Positivity of the mollifier makes the flux commutator small relative
to the smoothed density, without any bound on the unsmoothed density. -/
theorem flux_error (hf : JointPeriodicTest φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Config N d → ℝ, Integrable p (base N d) → (∀ y, 0 ≤ p y) →
      ∀ x, |convolve (bump N d n) (p * φ) x - φ x * convolve (bump N d n) p x| ≤
        ε * convolve (bump N d n) p x := by
  filter_upwards [close_of_bump hf hε] with n hn
  intro p hi hp x
  exact (bump_averaging N d n).flux hf hn hi hp x

end PeriodicFlow

end JabinWang
