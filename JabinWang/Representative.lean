import Mathlib.MeasureTheory.Integral.Pi

/-!
# A bounded, centered representative

The diagonal of the kernel is evaluated when a particle interacts with itself.
Agreement almost everywhere for the product law alone need not preserve these
values, so we keep track of the diagonal law separately.
-/

namespace JabinWang

open MeasureTheory

/-- Replace exceptional values and then exceptional rows by zero. This preserves
the original kernel almost everywhere under both laws. -/
theorem exists_bounded_centered_version {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ψ : X → X → ℝ} {B : ℝ}
    (hψ : Measurable (Function.uncurry ψ)) (hB : 0 ≤ B)
    (hb : ∀ᵐ u ∂μ.prod μ, |ψ u.1 u.2| ≤ B) (hd : ∀ᵐ x ∂μ, |ψ x x| ≤ B)
    (hc : ∀ᵐ z ∂μ, ∫ y, ψ z y ∂μ = 0) :
    ∃ φ : X → X → ℝ, Measurable (Function.uncurry φ) ∧ (∀ x y, |φ x y| ≤ B) ∧
      (∀ z, ∫ y, φ z y ∂μ = 0) ∧ (∀ᵐ u ∂μ.prod μ, ψ u.1 u.2 = φ u.1 u.2) ∧
      (∀ᵐ x ∂μ, ψ x x = φ x x) := by
  let g (x y : X) := if |ψ x y| ≤ B then ψ x y else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hψ) measurable_const)
      hψ measurable_const
  let m (x : X) := ∫ y, g x y ∂μ
  have hm : Measurable m := hg.stronglyMeasurable.integral_prod_right.measurable
  have hm0 : ∀ᵐ x ∂μ, m x = 0 := by
    filter_upwards [hc, Measure.ae_ae_of_ae_prod hb] with x hx hrow
    refine Eq.trans (integral_congr_ae ?_) hx
    filter_upwards [hrow] with y hy
    exact if_pos hy
  let φ (x y : X) := if m x = 0 then g x y else 0
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const)
      hg measurable_const
  · intro x y
    by_cases h : m x = 0
    · by_cases hxy : |ψ x y| ≤ B <;> simp [φ, g, h, hxy, hB]
    · simp [φ, h, hB]
  · intro z
    by_cases h : m z = 0
    · simpa only [φ, if_pos h] using (show ∫ y, g z y ∂μ = 0 from h)
    · simp [φ, h]
  · filter_upwards [hb, Measure.quasiMeasurePreserving_fst.ae hm0] with u hu hmu
    simp [φ, g, hu, hmu]
  · filter_upwards [hd, hm0] with x hx hmx
    simp [φ, g, hx, hmx]

end JabinWang
