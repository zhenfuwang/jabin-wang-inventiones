import JabinWang.MarginalKL
import JabinWang.ParticlePinsker

/-!
# Strong error of all k-particle marginals

The supremum ranges over all ordered selections of k distinct labels.
The distance is the L¹ norm with respect to the product base measure.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N k : ℕ}
  {p : (Fin N → X) → ℝ} {r v : X → ℝ}

noncomputable def marginalError (μ : Measure X) (k : ℕ) (p : (Fin N → X) → ℝ)
    (r : X → ℝ) : ℝ≥0∞ :=
  ⨆ a : Fin k ↪ Fin N, eLpNorm (marginalDensity μ a p - productDensity k r) 1
    (Measure.pi fun _ => μ)

theorem marginal_le_error (a : Fin k ↪ Fin N) :
    eLpNorm (marginalDensity μ a p - productDensity k r) 1 (Measure.pi fun _ => μ) ≤
      marginalError μ k p r :=
  le_iSup_of_le a le_rfl

variable [IsProbabilityMeasure μ]

theorem productDensity_congr (k : ℕ) (he : r =ᵐ[μ] v) :
    productDensity k r =ᵐ[Measure.pi (fun _ => μ)] productDensity k v := by
  have hi (i : Fin k) : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), r (x i) = v (x i) :=
    (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr hi] with x hx
  simp only [productDensity, hx]

theorem marginalError_congr {p' : (Fin N → X) → ℝ} (k : ℕ)
    (hp : p =ᵐ[Measure.pi fun _ => μ] p') (hr : r =ᵐ[μ] v) :
    marginalError μ k p r = marginalError μ k p' v :=
  iSup_congr fun a => eLpNorm_congr_ae ((marginalDensity_congr a hp).sub (productDensity_congr k hr))

/-- Convert a square bound without losing the infinite case. -/
theorem le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ y ^ (1 / 2 : ℝ) := by
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem ExchangeableDensity.marginalError_le (h : ExchangeableDensity μ p) (hk : 0 < k)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    marginalError μ k p r ≤ (2 * k * particleKL μ p r) ^ (1 / 2 : ℝ) := by
  apply iSup_le
  intro a
  exact le_sqrt_of_sq_le ((particleKL_pinsker hk (marginalDensity_nonneg a hp)
    (marginalDensity_mass a hn) (measurable_marginalDensity μ a hMp) hr hMr hR).trans
      (mul_le_mul_of_nonneg_left (h.marginalKL_le hk a hp hn hMp hr hMr hR) (by positivity)))

theorem cyclicMarginal_error_le [NeZero N] (hk : 0 < k) (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    eLpNorm (cyclicMarginal μ a p - productDensity k r) 1 (Measure.pi fun _ => μ) ≤
      (2 * k * particleKL μ p r) ^ (1 / 2 : ℝ) :=
  le_sqrt_of_sq_le ((particleKL_pinsker hk (cyclicMarginal_nonneg a hp)
    (cyclicMarginal_mass a hn) (measurable_cyclicMarginal μ a hMp) hr hMr hR).trans
      (mul_le_mul_of_nonneg_left (cyclicMarginalKL_le hk a hp hn hMp hr hMr hR) (by positivity)))

end JabinWang
