import Checks.SharpSolution
import JabinWang.Theorem1MarginalFisher

/-!
# A Fourier test for the projected gradients

Test every gradient witness against a single sine mode. This gives
the same signed derivative moment at every marginal order.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff

variable {k : ℕ} {s a : ℝ}
  {ρ : ℝ → (Fin k → Cell 2) → ℝ}
  {w : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}

noncomputable def wave (i : Fin k) (x : Fin k → Cell 2) := sin (x i 1 * (2 * π))

theorem wave_test (i : Fin k) : JointPeriodicTest (wave i) := by
  refine ⟨?_, fun b x => ?_, 1, fun _ => abs_sin_le_one _⟩
  · unfold wave
    fun_prop
  · simp only [wave, Pi.add_apply, add_mul, Real.sin_add_int_mul_two_pi]

theorem wave_partial (i : Fin k) (x : Fin k → Cell 2) :
    fderiv ℝ (wave i) x (Pi.single i (Pi.single 1 1)) = cosinePotential 1 (x i) * (2 * π) := by
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (x i)).comp x
    (hasFDerivAt_apply (𝕜 := ℝ) i x)).mul_const (2 * π)).sin
  rw [show fderiv ℝ (wave i) x = _ from hd.fderiv]
  simp [cosinePotential]

private theorem tensor_observable (i : Fin k) (p g : Cell 2 → ℝ)
    (hp : ∫ y, p y ∂torusVolume 2 = 1) :
    (∫ x, productDensity k p x * g (x i) ∂Measure.pi fun _ => torusVolume 2) =
      ∫ y, p y * g y ∂torusVolume 2 := by
  let q := fun j : Fin k => fun y => p y * (if j = i then g y else 1)
  have h (x : Fin k → Cell 2) : productDensity k p x * g (x i) = ∏ j, q j (x j) := by
    simp only [q, prod_mul_distrib, productDensity]
    simp
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod q, prod_eq_single i]
  · simp [q]
  · intro j _ hj
    simp [q, hj, hp]
  · simp

theorem wave_moment (hg : JointGradient ρ w shearBasis s)
    (hp : ρ s = productDensity k (tilt (cosinePotential 1) a)) (i : Fin k) :
    (∫ x, ⟪w i (s, x), shearBasis 1⟫ * wave i x ∂Measure.pi fun _ => torusVolume 2) =
      -(π * a) := by
  have h := hg i 1 _ (wave_test i)
  simp_rw [hp, wave_partial, ← mul_assoc] at h
  rw [integral_mul_const, integral_mul_const, tensor_observable i _ _ (cosine_mode.tilt_mass a),
    cosine_mode.tilt_test] at h
  linarith

end JabinWang.Checks.SharpHeat
