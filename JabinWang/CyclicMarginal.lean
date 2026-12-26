import JabinWang.CyclicCover

/-!
# Cyclic averages and individual marginals

An arbitrary law gives a probability density by averaging the N
translated marginals. For a cyclically invariant law the test identity
already holds for the individual marginal. Exchangeability suffices.
-/

namespace JabinWang
open MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] {N k : ℕ}
  {p : (Fin N → X) → ℝ} {φ : (Fin k → X) → ℝ}

def ExchangeableDensity (μ : Measure X) (p : (Fin N → X) → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Fin N), (fun x => p (x ∘ e)) =ᵐ[Measure.pi fun _ => μ] p

variable [NeZero N]

def CyclicDensity (μ : Measure X) (p : (Fin N → X) → ℝ) : Prop :=
  ∀ l : Fin N, (fun x => p (x ∘ Equiv.addLeft l)) =ᵐ[Measure.pi fun _ => μ] p

noncomputable def cyclicMarginal (μ : Measure X) (a : Fin k ↪ Fin N)
    (p : (Fin N → X) → ℝ) (y : Fin k → X) : ℝ :=
  (∑ l, marginalDensity μ (shiftLabels a l) p y) / N

variable {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem ExchangeableDensity.cyclic (h : ExchangeableDensity μ p) : CyclicDensity μ p :=
  fun l => h (Equiv.addLeft l)

theorem measurable_cyclicMarginal (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin k ↪ Fin N) (hp : Measurable p) : Measurable (cyclicMarginal μ a p) :=
  (Finset.measurable_sum univ fun _ _ => measurable_marginalDensity μ _ hp).div_const _

theorem cyclicMarginal_nonneg (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x) :
    ∀ᵐ y ∂Measure.pi (fun _ => μ), 0 ≤ cyclicMarginal μ a p y := by
  filter_upwards [ae_all_iff.mpr fun l => marginalDensity_nonneg (shiftLabels a l) hp] with y hy
  exact div_nonneg (sum_nonneg fun l _ => hy l) (Nat.cast_nonneg _)

theorem cyclicMarginal_mass (a : Fin k ↪ Fin N)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) :
    (∫ y, cyclicMarginal μ a p y ∂Measure.pi fun _ => μ) = 1 := by
  have h l := marginalDensity_mass (shiftLabels a l) hm
  unfold cyclicMarginal
  rw [integral_div, integral_finset_sum univ (fun l _ => integrable_of_integral_eq_one (h l))]
  simp [h, NeZero.ne N]

omit [IsProbabilityMeasure μ] in
theorem integral_cyclicTest (a : Fin k ↪ Fin N)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hφ : BoundedObservable φ) :
    (∫ x, p x * cyclicTest a φ x ∂Measure.pi fun _ => μ) =
      (∑ l, ∫ x, p x * φ (x ∘ shiftLabels a l) ∂Measure.pi fun _ => μ) / k := by
  have hi l := (hφ.projection (shiftLabels a l)).weighted (integrable_of_integral_eq_one hm)
  simp only [cyclicTest, ← mul_div_assoc, mul_sum, integral_div,
    integral_finset_sum univ (fun l _ => hi l)]

theorem cyclicMarginal_test (a : Fin k ↪ Fin N)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hφ : BoundedObservable φ) :
    (∫ x, p x * cyclicTest a φ x ∂Measure.pi fun _ => μ) =
      N * (∫ y, cyclicMarginal μ a p y * φ y ∂Measure.pi fun _ => μ) / k := by
  have hi l := hφ.weighted (integrable_of_integral_eq_one (marginalDensity_mass (shiftLabels a l) hm))
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [integral_cyclicTest a hm hφ]
  simp only [cyclicMarginal, div_mul_eq_mul_div, sum_mul, integral_div,
    integral_finset_sum univ (fun l _ => hi l), mul_div_cancel₀ _ hn,
    fun l => marginalDensity_test (shiftLabels a l) hm hφ]

theorem CyclicDensity.marginal_test (h : CyclicDensity μ p) (a : Fin k ↪ Fin N)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hφ : BoundedObservable φ) :
    (∫ x, p x * cyclicTest a φ x ∂Measure.pi fun _ => μ) =
      N * (∫ y, marginalDensity μ a p y * φ y ∂Measure.pi fun _ => μ) / k := by
  have he (l : Fin N) : (∫ x, p x * φ (x ∘ shiftLabels a l) ∂Measure.pi fun _ => μ) =
      ∫ x, p x * φ (x ∘ a) ∂Measure.pi fun _ => μ := by
    have hp := (measurePreserving_piCongrLeft (fun _ : Fin N => μ) (Equiv.addLeft l)).symm
    refine Eq.trans ?_ (hp.integral_comp' (fun x => p x * φ (x ∘ a)))
    exact integral_congr_ae ((h l).symm.mul (ae_eq_refl _))
  rw [integral_cyclicTest a hm hφ, marginalDensity_test a hm hφ]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end JabinWang
