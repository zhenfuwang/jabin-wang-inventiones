import JabinWang.YoungSquare
import JabinWang.TensorMoment

/-!
# Detecting small deviations using a fourth moment under the reference law
-/

namespace JabinWang

open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : X → ℝ} {A M : ℝ}

theorem test_variation_square (hf : MemLp f 2 μ) (hg : BoundedObservable g)
    (ha : 0 ≤ A) (hm : 0 ≤ M) (hA : (∫ x, f x ^ 2 ∂μ) ≤ A^2)
    (hM : (∫ x, g x ^ 4 ∂μ) ≤ M^2) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, ‖f x‖ ∂μ) * (A*M) := by
  have h := integral_sqrt_mul_sqrt_le hf.integrable_sq ((hg.pow 4).integrable μ)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => by positivity)
  have hu := h.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha,hA⟩)
    (Real.sqrt_le_iff.mpr ⟨hm,hM⟩) (Real.sqrt_nonneg _) ha)
  have he (x) : √(g x ^ 4) = g x ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul,Real.sqrt_sq (sq_nonneg _)]
  simp only [he, Real.sqrt_sq_eq_abs] at hu
  have hi := hf.integrable (by norm_num)
  have hk : Integrable (fun x => |f x| * g x^2) μ := (hg.pow 2).weighted hi.abs
  have hh := (weighted_square hi hk).trans
    (mul_le_mul_of_nonneg_left hu (integral_nonneg fun _ => abs_nonneg _))
  simpa only [Real.norm_eq_abs] using hh

/-- A test with a nonvanishing scaled mean detects linear order in
variation if the same scale bounds the centered L² norm. -/
theorem variation_of_moment {s c : ℝ} (hf : MemLp f 2 μ) (hg : BoundedObservable g)
    (hs : 0 ≤ s) (ha : 0 < A) (hm : 0 < M)
    (hA : (∫ x, f x ^ 2 ∂μ) ≤ (A*s)^2) (hM : (∫ x, g x ^ 4 ∂μ) ≤ M^2)
    (hc : c * s^2 ≤ (∫ x, f x * g x ∂μ)^2) :
    ENNReal.ofReal (c / (A*M) * s) ≤ eLpNorm f 1 μ := by
  rcases hs.eq_or_lt with he|he
  · simp [← he]
  have hh := hc.trans (test_variation_square hf hg (mul_nonneg ha.le hs) hm.le hA hM)
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hf.integrable (by norm_num))]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [hh]

end JabinWang
