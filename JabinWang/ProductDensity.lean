import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product densities and product laws

The reference law in Theorem 1 can be written using either the product
density relative to the base measure or the product of the one-particle
probability laws. The two descriptions agree on every measurable rectangle.
-/

namespace JabinWang
open MeasureTheory

/-- The tensor product of `N` copies of the one-particle density `r`. -/
noncomputable def productDensity {X : Type*} (N : ℕ) (r : X → ℝ) (x : Fin N → X) : ℝ :=
  ∏ i, r (x i)

variable {X : Type*} {r : X → ℝ}

theorem productDensity_nonneg (N : ℕ) (hr : ∀ x, 0 ≤ r x) (x : Fin N → X) :
    0 ≤ productDensity N r x :=
  Finset.prod_nonneg fun i _ => hr (x i)

variable [MeasurableSpace X] {ν : Measure X}

theorem measurable_productDensity (N : ℕ) (h : Measurable r) :
    Measurable (productDensity N r) :=
  Finset.measurable_prod (f := fun i (x : Fin N → X) => r (x i)) Finset.univ
    fun i _ => h.comp (measurable_pi_apply i)

/-- Nonnegativity and mass one make the weighted base measure a probability law. -/
theorem isProbabilityMeasure_withDensity_of_mass (hr : ∀ x, 0 ≤ r x)
    (hm : ∫ x, r x ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (r x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hm) (ae_of_all ν hr),
    hm, ENNReal.ofReal_one]

variable [SigmaFinite ν]

/-- Normalization of the product density, including the empty product. -/
theorem integral_productDensity (N : ℕ) (hm : ∫ x, r x ∂ν = 1) :
    (∫ x, productDensity N r x ∂(Measure.pi fun _ => ν)) = 1 := by
  unfold productDensity
  rw [integral_fintype_prod_eq_pow, hm, one_pow]

/-- Weighting the product measure by the product density gives the law of
independent samples from the one-particle distribution. -/
theorem withDensity_productDensity (N : ℕ) (hr : ∀ x, 0 ≤ r x) (h : Measurable r)
    (hm : ∫ x, r x ∂ν = 1) :
    (Measure.pi (fun _ : Fin N => ν)).withDensity (fun x => ENNReal.ofReal (productDensity N r x)) =
      Measure.pi (fun _ : Fin N => ν.withDensity fun x => ENNReal.ofReal (r x)) := by
  haveI := isProbabilityMeasure_withDensity_of_mass hr hm
  have hi : Integrable r ν :=
    ⟨h.aestronglyMeasurable, (integrable_of_integral_eq_one hm).hasFiniteIntegral⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpi : Integrable (productDensity N r) (Measure.pi fun i => ν.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => r) fun _ => hi.integrableOn
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hpi (ae_of_all _ (productDensity_nonneg N hr))]
  unfold productDensity
  rw [integral_fintype_prod_eq_prod (fun _ : Fin N => r),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hr)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hr)

end JabinWang
