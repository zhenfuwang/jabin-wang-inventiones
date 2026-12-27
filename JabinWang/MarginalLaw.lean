import JabinWang.DensityOverlap
import JabinWang.MarginalDensity

/-!
# Pushforwards of the particle laws

Taking the marginal in (7) gives precisely the law of the observed
coordinates. The product reference stays a product under any common
measurable observation.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {N k : ℕ}

theorem lawOfDensity_apply {f : X → ℝ} (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    {s : Set X} (hs : MeasurableSet s) :
    lawOfDensity μ f s = ENNReal.ofReal (∫ x, f x * s.indicator (fun _ => (1 : ℝ)) x ∂μ) := by
  rw [lawOfDensity, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (ae_restrict_of_ae hf), ← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

variable [IsProbabilityMeasure μ]

theorem lawOfDensity_marginal {f : (Fin N → X) → ℝ}
    (a : Fin k ↪ Fin N) (hf : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => μ) = 1) :
    lawOfDensity (Measure.pi fun _ => μ) (marginalDensity μ a f) =
      (lawOfDensity (Measure.pi fun _ => μ) f).map (fun x => x ∘ a) := by
  ext s hs
  have hp := (measurePreserving_projection μ a).measurable
  have ht : BoundedObservable (s.indicator (fun _ => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator hs, 1, fun y => ?_⟩
    by_cases hy : y ∈ s <;> simp [hy]
  rw [Measure.map_apply hp hs,
    lawOfDensity_apply (integrable_of_integral_eq_one (marginalDensity_mass a hm))
      (marginalDensity_nonneg a hf) hs,
    lawOfDensity_apply (integrable_of_integral_eq_one hm) hf (hp hs),
    marginalDensity_test a hm ht]
  congr 1

theorem lawOfDensity_product_map {r : X → ℝ} {j : X → Y} (k : ℕ) (hj : Measurable j)
    (hr : ∀ x, 0 ≤ r x) (h : Measurable r) (hm : ∫ x, r x ∂μ = 1) :
    (lawOfDensity (Measure.pi fun _ => μ) (productDensity k r)).map (fun x i => j (x i)) =
      Measure.pi (fun _ : Fin k => (lawOfDensity μ r).map j) := by
  haveI : IsProbabilityMeasure (lawOfDensity μ r) := lawOfDensity_probability (ae_of_all _ hr) hm
  have he : lawOfDensity (Measure.pi fun _ => μ) (productDensity k r) =
      Measure.pi (fun _ : Fin k => lawOfDensity μ r) := withDensity_productDensity k hr h hm
  rw [he]
  exact Measure.pi_map_pi (μ := fun _ : Fin k => lawOfDensity μ r) (f := fun _ => j)
    (fun _ => hj.aemeasurable)

end JabinWang
