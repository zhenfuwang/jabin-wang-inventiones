import JabinWang.TorusLaw
import JabinWang.MarginalError

/-!
# The entropy-to-transport estimate in Remark 5

First couple the common part on the diagonal. Pinsker's inequality
converts the remaining mass to the normalized relative entropy of
the k-particle marginal itself. This step needs no exchangeability.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {d k N : ℕ} {f : (Fin k → Cell d) → ℝ} {r : Cell d → ℝ} {p : ℝ}

/-- Transport bound on the flat torus in terms of the full L¹ error. -/
noncomputable def transportBound (p : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  1 / 2 * (δ / 2) ^ (1 / p)

theorem transportBound_mono (hp : 0 < p) : Monotone (transportBound p) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right h 2) (by positivity)) (by positivity)

theorem transportBound_zero (hp : 0 < p) : transportBound p 0 = 0 := by
  rw [transportBound, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p),
    mul_zero]

theorem transportBound_of_sq_le (hp : 0 < p) {δ H : ℝ≥0∞} (h : δ ^ 2 ≤ 2 * k * H) :
    transportBound p δ ≤ 1 / 2 * (k * H / 2) ^ (1 / (2 * p)) := by
  have he : (δ / 2) ^ 2 ≤ k * H / 2 := by
    rw [div_eq_mul_inv, mul_pow]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv]
    calc
      _ = k * H * (2 : ℝ≥0∞)⁻¹ * (2 * 2⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ENNReal.rpow_le_rpow (le_sqrt_of_sq_le he) (by positivity : 0 ≤ 1 / p)).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_one_div]

theorem torusLaw_transport_le (hp : 0 < p)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) (hMf : Measurable f)
    (hr : ∀ x, 0 ≤ r x) (hMr : Measurable r) (hn : ∫ x, r x ∂torusVolume d = 1) :
    wasserstein p (torusLaw f) (torusLaw (productDensity k r)) ≤
      transportBound p (eLpNorm (f - productDensity k r) 1 (Measure.pi fun _ => torusVolume d)) :=
  wasserstein_density_map_le continuous_torusProjection.measurable hp torus_edist_le hf
    (ae_of_all _ (productDensity_nonneg k hr)) hm (integral_productDensity k hn)
    hMf (measurable_productDensity k hMr)

/-- Remark 5 with an explicit constant for the maximum geodesic distance.
The exponent is valid also for 0 < p < 1 as a bound on the cost functional. -/
theorem remark5 (hp : 0 < p) (hk : 0 < k)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) (hMf : Measurable f)
    (hr : ∀ x, 0 < r x) (hMr : Measurable r) (hn : ∫ x, r x ∂torusVolume d = 1) :
    wasserstein p (torusLaw f) (Measure.pi fun _ : Fin k => torusReferenceLaw r) ≤
      1 / 2 * (k * particleKL (torusVolume d) f r / 2) ^ (1 / (2 * p)) := by
  rw [← torusLaw_product k (fun x => (hr x).le) hMr hn]
  exact (torusLaw_transport_le hp hf hm hMf (fun x => (hr x).le) hMr hn).trans
    (transportBound_of_sq_le hp (particleKL_pinsker hk hf hm hMf hr hMr hn))

/-- The stated marginal form, directly on the pushforward of the joint law. -/
theorem remark5_marginal {q : (Fin N → Cell d) → ℝ} (hp : 0 < p) (hk : 0 < k)
    (a : Fin k ↪ Fin N) (hq : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ q x)
    (hm : (∫ x, q x ∂Measure.pi fun _ => torusVolume d) = 1) (hMq : Measurable q)
    (hr : ∀ x, 0 < r x) (hMr : Measurable r) (hn : ∫ x, r x ∂torusVolume d = 1) :
    wasserstein p ((torusLaw q).map (fun x => x ∘ a))
        (Measure.pi fun _ : Fin k => torusReferenceLaw r) ≤
      1 / 2 * (k * particleKL (torusVolume d) (marginalDensity (torusVolume d) a q) r / 2)
        ^ (1 / (2 * p)) := by
  rw [← torusLaw_marginal a hq hm]
  exact remark5 hp hk (marginalDensity_nonneg a hq) (marginalDensity_mass a hm)
    (measurable_marginalDensity _ a hMq) hr hMr hn

end JabinWang
