import JabinWang.LevelSums
import JabinWang.GridLevel

/-!
# Summing the Sobolev costs of level cutoffs

Smooth composition preserves periodicity. Since the derivative bands
are disjoint, summing their variations does not cost a factor equal
to the number of levels.
-/

namespace JabinWang.Level
open MeasureTheory Finset Real

variable {d : ℕ} {φ : Cell d → ℝ} {a C : ℝ}

theorem band_test (h : PeriodicTest φ) (a : ℝ) (k : ℕ) :
    PeriodicTest (band a k ∘ φ) :=
  ⟨(band_smooth a k).comp h.1, fun b x => congrArg (band a k) (h.2 b x)⟩

theorem band_partial (h : PeriodicTest φ) (a : ℝ) (k : ℕ) (j : Fin d) (x : Cell d) :
    cellPartial j (band a k ∘ φ) x = deriv (band a k) (φ x) * cellPartial j φ x := by
  have hd := ((band_smooth a k).differentiable (by simp) (φ x)).hasDerivAt
  have he := hd.comp_hasFDerivAt x (h.1.differentiable (by simp) x).hasFDerivAt
  rw [cellPartial, he.fderiv]
  simp [cellPartial]

theorem band_integrals (h : PeriodicTest φ) (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ range n, (∫ x, |(band a k ∘ φ) x| ∂torusVolume d) ≤
      (∫ x, |φ x| ∂torusVolume d) + a := by
  have hi (k : ℕ) (_ : k ∈ range n) := (band_test h a k).integrable.abs
  rw [← integral_finset_sum _ hi]
  refine le_trans (integral_mono (integrable_finset_sum _ hi)
    (h.integrable.abs.add (integrable_const a)) (fun x => band_sum ha n (φ x))) ?_
  rw [integral_add' h.integrable.abs (integrable_const a)]
  simp

theorem partial_integrals (h : PeriodicTest φ) (ha : 0 < a)
    (hC : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C) (n : ℕ) (j : Fin d) :
    ∑ k ∈ range n, (∫ x, ‖cellPartial j (band a k ∘ φ) x‖ ∂torusVolume d) ≤
      C * ∫ x, ‖cellPartial j φ x‖ ∂torusVolume d := by
  have hi (k : ℕ) (_ : k ∈ range n) := ((band_test h a k).partial j).integrable.norm
  rw [← integral_finset_sum _ hi, ← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ hi) ((h.partial j).integrable.norm.const_mul C) ?_
  intro x
  simp only [band_partial h, norm_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (band_deriv_sum ha hC hb n (φ x)) (norm_nonneg _)

theorem band_variations (h : PeriodicTest φ) (ha : 0 < a)
    (hC : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C) (n : ℕ) :
    ∑ k ∈ range n, testVariation (band a k ∘ φ) ≤ C * testVariation φ := by
  unfold testVariation
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun j _ => partial_integrals h ha hC hb n j

end JabinWang.Level
