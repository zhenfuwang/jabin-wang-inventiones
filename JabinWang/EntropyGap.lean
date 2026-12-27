import JabinWang.ParticlePinsker
import JabinWang.WeakEntropy
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A quantitative consequence of the entropy dual formula

Two probability densities nearly attaining the same dual test are
close in L¹. The common tilted measure is positive even where either
density vanishes. This avoids a lower bound on the limiting density.
-/

namespace JabinWang
open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {p q φ ψ : X → ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem BoundedObservable.add (h : BoundedObservable φ) (k : BoundedObservable ψ) :
    BoundedObservable (φ + ψ) := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨D, hD⟩ := k.bounded
  exact ⟨h.measurable.add k.measurable, C + D, fun x =>
    (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem logMoment_tilted (μ : Measure X) [IsProbabilityMeasure μ]
    (h : BoundedObservable φ) (k : BoundedObservable ψ) :
    logMoment (μ.tilted φ) ψ = logMoment μ (φ + ψ) - logMoment μ φ := by
  unfold logMoment
  rw [integral_exp_tilted, Real.log_div
    (integral_exp_pos ((h.add k).exponential.integrable μ)).ne'
    (integral_exp_pos (h.exponential.integrable μ)).ne']

/-- The gap between entropy and a dual lower bound. -/
noncomputable def entropyGap (μ : Measure X) (p φ : X → ℝ) : ℝ :=
  logPairing μ p p - entropyTest μ p (fun _ => 1) φ

theorem FiniteEntropyDensity.tilted_test (hp : FiniteEntropyDensity μ p)
    (h : BoundedObservable φ) (k : BoundedObservable ψ) :
    (∫ x, p x * ψ x ∂μ) ≤ entropyGap μ p φ + logMoment (μ.tilted φ) ψ := by
  have ht := entropy_variational (Φ := φ + ψ) hp.nonneg hp.mass hp.finite
    ((h.add k).weighted hp.integrable) ((h.add k).exponential.integrable μ)
  simp_rw [Pi.add_apply, mul_add] at ht
  rw [integral_add (h.weighted hp.integrable) (k.weighted hp.integrable)] at ht
  rw [logMoment_tilted μ h k]
  simp only [entropyGap, entropyTest, logPairing, one_mul, logMoment, Pi.add_apply]
  linarith only [ht, log_le_sub_one_of_pos (integral_exp_pos (h.exponential.integrable μ))]

theorem l1_sq_le_entropyGap (hp : FiniteEntropyDensity μ p) (hq : FiniteEntropyDensity μ q)
    (hmp : Measurable p) (hmq : Measurable q) (h : BoundedObservable φ) :
    (∫ x, ‖(p - q) x‖ ∂μ) ^ 2 ≤ 4 * (entropyGap μ p φ + entropyGap μ q φ) := by
  haveI := isProbabilityMeasure_tilted (h.exponential.integrable μ)
  obtain ⟨ψ, hψ, hb, he⟩ := l1_sign_test hmp hmq hp.integrable hq.integrable
  have hu := test_gap_sq_le hp.mass hψ hb (fun _ => hp.tilted_test h)
  have hv := test_gap_sq_le hq.mass hψ hb (fun _ => hq.tilted_test h)
  rw [he]
  generalize (∫ x, p x * ψ x ∂μ) = a at *
  generalize (∫ x, q x * ψ x ∂μ) = b at *
  generalize (∫ x, ψ x ∂μ.tilted φ) = c at *
  linarith only [hu, hv, sq_nonneg (a + b - 2 * c)]

end JabinWang
