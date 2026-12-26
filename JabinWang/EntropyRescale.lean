import JabinWang.Theorem1AE
import JabinWang.EntropyDual

/-!
# Rescaling the kernel bound in Theorem 1

A factor of four in the potential estimates costs a factor of sixteen
in the common constant. Positivity of relative entropy lets us compare
the exponential factors directly at every trace.
-/

namespace JabinWang
open MeasureTheory

/-- The zero test in the entropy duality formula gives nonnegativity
without a pointwise lower bound on the particle density. -/
theorem particleEntropy_nonneg {N : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SigmaFinite ν] {ρ : (Fin N → X) → ℝ} {r : X → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hmass : (∫ x, ρ x ∂Measure.pi (fun _ => ν)) = 1)
    (hr : ∀ x, 0 < r x) (hrmass : (∫ x, r x ∂ν) = 1)
    (hi : Integrable (fun x => ρ x * Real.log (ρ x / productDensity N r x))
      (Measure.pi fun _ => ν)) :
    0 ≤ particleEntropy ν ρ r := by
  have hp (x : Fin N → X) : 0 < productDensity N r x := Finset.prod_pos fun i _ => hr (x i)
  have hm := integral_productDensity N hrmass
  have hh := entropyTest_le (φ := fun _ => 0) (ae_of_all _ hρ) (ae_of_all _ hp)
    hmass hm hi measurable_const ⟨0, by simp⟩
  refine div_nonneg ?_ (Nat.cast_nonneg N)
  simpa [entropyTest, hm] using hh

/-- The diffusion term already gives a nonnegative lower bound on the
common constant. -/
theorem theorem1Constant_nonneg {d : ℕ} {β E₀ D c G A : ℝ}
    (hβ : 0 < β) (hE : 0 ≤ E₀) (hD : 0 ≤ D) :
    0 ≤ theorem1Constant d β E₀ D c G A := by
  unfold theorem1Constant diffusionConstant
  exact le_trans (by positivity) (le_max_left _ _)

/-- Absorb the potential bound into the common constant in both the
growth rate and the viscosity error of the entropy estimate. -/
theorem entropyUpperBound_rescale {N : ℕ} {H M K σ σN s : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (h : 0 ≤ entropyUpperBound N H M (4 * K) σ σN s) :
    entropyUpperBound N H M (4 * K) σ σN s ≤ entropyUpperBound N H (16 * M) K σ σN s := by
  unfold entropyUpperBound at h ⊢
  have hrate : M * (4 * K + (4 * K) ^ 2) ≤ 16 * M * (K + K ^ 2) := by
    linarith only [mul_nonneg hM hK]
  have herr : M * (1 + s * (1 + (4 * K) ^ 2)) ≤ 16 * M * (1 + s * (1 + K ^ 2)) := by
    linarith only [hM, mul_nonneg hM hs]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hs))
    (add_le_add_left (mul_le_mul_of_nonneg_right herr (abs_nonneg _)) _)
    ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp h) (Real.exp_pos _).le

end JabinWang
