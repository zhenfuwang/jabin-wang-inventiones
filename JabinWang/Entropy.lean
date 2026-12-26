import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Entropy under a probability reference measure

For a likelihood ratio `f` with respect to the reference law `μ`, equation (11)
is the entropy of `f` divided by the number of particles. The proof of Lemma 1
allows unbounded observables with the indicated integrability properties.
-/

namespace JabinWang
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {f Φ : Ω → ℝ} {η : ℝ}

/-- Relative entropy per particle, using a density with respect to the reference law. -/
noncomputable def normalizedEntropy (N : ℕ) (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x * Real.log (f x) ∂μ) / N

/-- The exponential tangent inequality, including at zero density. -/
theorem mul_le_entropy_exp {x : ℝ} (hx : 0 ≤ x) (y : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    x * y ≤ x * Real.log x + x * (Real.log Z - 1) + Real.exp y / Z := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using (div_nonneg (Real.exp_pos y).le hZ.le)
  have ht := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (y - Real.log Z - Real.log x)) h.le
  rw [Real.exp_sub, Real.exp_log h, div_mul_cancel₀ _ h.ne', Real.exp_sub, Real.exp_log hZ] at ht
  linarith

variable [IsProbabilityMeasure μ]

/-- Entropy bounds an expectation by the log moment generating function. -/
theorem entropy_variational (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hm : ∫ x, f x ∂μ = 1)
    (he : Integrable (fun x => f x * Real.log (f x)) μ)
    (ho : Integrable (fun x => f x * Φ x) μ)
    (hexp : Integrable (fun x => Real.exp (Φ x)) μ) :
    (∫ x, f x * Φ x ∂μ) ≤ (∫ x, f x * Real.log (f x) ∂μ) +
      Real.log (∫ x, Real.exp (Φ x) ∂μ) := by
  let Z := ∫ x, Real.exp (Φ x) ∂μ
  have hZ : 0 < Z := integral_exp_pos hexp
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  have hlin := hfi.mul_const (Real.log Z - 1)
  have hbound := integral_mono_ae ho ((he.add hlin).add (hexp.div_const Z))
    (hf.mono fun x hx => mul_le_entropy_exp hx (Φ x) hZ)
  have hsum : Integrable (fun x => f x * Real.log (f x) + f x * (Real.log Z - 1)) μ := he.add hlin
  simp only [Pi.add_apply] at hbound
  rw [integral_add hsum (hexp.div_const Z), integral_add he hlin,
    integral_mul_const, integral_div, hm] at hbound
  change _ ≤ _ + 1 * (Real.log Z - 1) + Z / Z at hbound
  rw [div_self hZ.ne'] at hbound
  change _ ≤ _ + Real.log Z
  linarith

/-- Lemma 1 with a positive tilt and the normalization of equation (11). -/
theorem entropy_inequality (hN : 0 < N) (hη : 0 < η) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hm : ∫ x, f x ∂μ = 1) (he : Integrable (fun x => f x * Real.log (f x)) μ)
    (ho : Integrable (fun x => f x * Φ x) μ)
    (hexp : Integrable (fun x => Real.exp (N * η * Φ x)) μ) :
    (∫ x, f x * Φ x ∂μ) ≤ (normalizedEntropy N μ f +
      Real.log (∫ x, Real.exp (N * η * Φ x) ∂μ) / N) / η := by
  have heq : ∀ x, f x * (N * η * Φ x) = N * η * (f x * Φ x) := fun x => by ring
  have hs : Integrable (fun x => f x * (N * η * Φ x)) μ := by
    simp_rw [heq]
    exact ho.const_mul _
  have hv := entropy_variational (Φ := fun x => N * η * Φ x) hf hm he hs hexp
  simp_rw [heq, integral_const_mul] at hv
  rw [normalizedEntropy, ← add_div, le_div_iff₀ hη, le_div_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  convert hv using 1
  ring

/-- A probability density with finite relative entropy against the chosen law. -/
structure FiniteEntropyDensity (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  mass : ∫ x, f x ∂μ = 1
  finite : Integrable (fun x => f x * Real.log (f x)) μ

namespace FiniteEntropyDensity

omit [IsProbabilityMeasure μ] in
theorem integrable (hf : FiniteEntropyDensity μ f) : Integrable f μ :=
  integrable_of_integral_eq_one hf.mass

/-- Nonnegativity follows by testing the variational inequality at zero. -/
theorem normalizedEntropy_nonneg (hf : FiniteEntropyDensity μ f) (N : ℕ) :
    0 ≤ normalizedEntropy N μ f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  simpa using entropy_variational (Φ := fun _ => 0) hf.nonneg hf.mass hf.finite
    (by simp) (by simp)

omit [IsProbabilityMeasure μ] in
/-- Two exponential moments suffice for integrability under the new law.
This avoids assuming bounded kernels for the signed interaction in (36). -/
theorem integrable_mul (hf : FiniteEntropyDensity μ f)
    (hp : Integrable (fun x => Real.exp (Φ x)) μ)
    (hm : Integrable (fun x => Real.exp (-Φ x)) μ) :
    Integrable (fun x => f x * Φ x) μ := by
  have hΦ : AEStronglyMeasurable Φ μ := by
    simpa [Function.comp_def] using hp.aemeasurable.log.aestronglyMeasurable
  refine (((hf.finite.sub hf.integrable).add hp).add hm).mono'
    (hf.integrable.aestronglyMeasurable.mul hΦ) ?_
  filter_upwards [hf.nonneg] with x hx
  simp only [Real.norm_eq_abs, Pi.add_apply, Pi.sub_apply]
  have h₁ := mul_le_entropy_exp hx (Φ x) zero_lt_one
  have h₂ := mul_le_entropy_exp hx (-Φ x) zero_lt_one
  rw [Real.log_one, div_one] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [Real.exp_pos (Φ x)], by linarith [Real.exp_pos (-Φ x)]⟩

/-- Transfer an exponential bound for an extensive observable to a bound
on its expectation per particle. -/
theorem expectation_le (hf : FiniteEntropyDensity μ f) (N : ℕ) {C : ℝ}
    (ho : Integrable (fun x => f x * Φ x) μ)
    (hp : Integrable (fun x => Real.exp (Φ x)) μ)
    (hc : (∫ x, Real.exp (Φ x) ∂μ) ≤ C) :
    (∫ x, f x * Φ x ∂μ) / N ≤ normalizedEntropy N μ f + Real.log C / N := by
  rw [normalizedEntropy, ← add_div]
  exact div_le_div_of_nonneg_right ((entropy_variational hf.nonneg hf.mass hf.finite ho hp).trans
    (add_le_add_left (Real.log_le_log (integral_exp_pos hp) hc) _)) (Nat.cast_nonneg _)

end FiniteEntropyDensity

end JabinWang
