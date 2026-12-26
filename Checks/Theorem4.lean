import JabinWang.Theorem4

/-!
# A rank-one kernel test

The first and second factors may be different. Both have to be centered.
The test uses a constant envelope and keeps all self-interactions.
-/

namespace JabinWang.Checks
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

example {f h : X → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hfm : ∫ x, f x ∂μ = 0) (hhm : ∫ y, h y ∂μ = 0)
    (hf1 : ∀ x, |f x| ≤ 1) (hh1 : ∀ y, |h y| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hs : (4 * Real.exp 1 ^ 2 * B) ^ 2 < 1)
    {N : ℕ} (hN : 0 < N) :
    (∫ x : Fin N → X, Real.exp (meanInteraction (fun u v => B * f u * h v) x)
      ∂(Measure.pi fun _ => μ)) ≤ 2 / (1 - (4 * Real.exp 1 ^ 2 * B) ^ 2) := by
  let φ (u v : X) := B * f u * h v
  have hm : Measurable (Function.uncurry φ) :=
    (measurable_const.mul (hf.comp measurable_fst)).mul (hh.comp measurable_snd)
  have hc : DoubleCentered μ φ := by
    constructor
    · intro z
      simp only [φ, integral_mul_const, integral_const_mul, hfm, mul_zero, zero_mul]
    · intro x
      simp only [φ, integral_const_mul, hhm, mul_zero]
  have hbound : ∀ᵐ u ∂μ, ∀ v, |φ u v| ≤ B := by
    refine ae_of_all _ fun u v => ?_
    simp only [φ, abs_mul, abs_of_nonneg hB]
    exact (mul_le_of_le_one_right (by positivity) (hh1 v)).trans
      (mul_le_of_le_one_right hB (hf1 u))
  have hlp : LpGrowth μ (fun _ => B) B := by
    intro n hn
    refine ⟨memLp_const _, ?_⟩
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [eLpNorm_const B hn0 (NeZero.ne μ)]
    simpa [Real.norm_of_nonneg hB] using
      (le_mul_of_one_le_left hB (show 1 ≤ (n : ℝ) by exact_mod_cast hn))
  exact (theorem4_of_envelope hm hc (fun _ => hB) hbound hlp hB hN le_rfl hs).2

end JabinWang.Checks
