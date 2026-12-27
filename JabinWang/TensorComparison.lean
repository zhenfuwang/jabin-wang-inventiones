import JabinWang.TensorMoment
import JabinWang.TensorMarginal

/-!
# L¹ comparisons of two product densities
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p q r s : X → ℝ} {k : ℕ}

theorem productDensity_insert (p : X → ℝ) (i : Fin (k+1)) (z : X × (Fin k → X)) :
    productDensity (k+1) p ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm z) =
      p z.1 * productDensity k p z.2 := by
  simp only [productDensity, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

private theorem integrable_cross (hp : Integrable p μ) (hq : Integrable q μ)
    (hr : Integrable r μ) (hs : Integrable s μ) (a b : ℝ) (k : ℕ) :
    Integrable (fun z : X × (Fin k → X) =>
      |a * (p z.1 * productDensity k r z.2) - b * (q z.1 * productDensity k s z.2)|)
      (μ.prod (Measure.pi fun _ => μ)) := by
  have ha : Integrable (productDensity k r) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ => r) fun _ => hr
  have hb : Integrable (productDensity k s) (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (f := fun _ => s) fun _ => hs
  exact (((hp.mul_prod ha).const_mul a).sub ((hq.mul_prod hb).const_mul b)).abs

/-- A scalar L¹ comparison for all weights tensorizes. The two
independent arguments are replaced one at a time. -/
theorem tensor_l1_comparison (hp : Integrable p μ) (hq : Integrable q μ)
    (hr : Integrable r μ) (hs : Integrable s μ)
    (h : ∀ a b : ℝ, (∫ x, |a * p x - b * q x| ∂μ) ≤ ∫ x, |a * r x - b * s x| ∂μ)
    (k : ℕ) (a b : ℝ) :
    (∫ x, |a * productDensity k p x - b * productDensity k q x| ∂Measure.pi fun _ => μ) ≤
      ∫ x, |a * productDensity k r x - b * productDensity k s x| ∂Measure.pi fun _ => μ := by
  induction k generalizing a b with
  | zero => simp [productDensity]
  | succ k ih =>
    let m := Measure.pi (fun _ : Fin k => μ)
    let i : Fin (k+1) := 0
    have he := (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
    have hu := integrable_cross hp hq hp hq a b k
    have hv := integrable_cross hp hq hr hs a b k
    have hw := integrable_cross hr hs hr hs a b k
    rw [← he.integral_comp', ← he.integral_comp' (fun x =>
      |a * productDensity (k+1) r x - b * productDensity (k+1) s x|)]
    simp only [productDensity_insert]
    trans ∫ z, |a * (p z.1 * productDensity k r z.2) - b * (q z.1 * productDensity k s z.2)|
      ∂μ.prod m
    · rw [integral_prod _ hu, integral_prod _ hv]
      refine integral_mono hu.integral_prod_left hv.integral_prod_left fun x => ?_
      simpa only [mul_assoc] using ih (a * p x) (b * q x)
    · rw [integral_prod_symm _ hv, integral_prod_symm _ hw]
      refine integral_mono hv.integral_prod_right hw.integral_prod_right fun y => ?_
      simpa only [mul_assoc, mul_comm (productDensity k r y), mul_comm (productDensity k s y)]
        using h (a * productDensity k r y) (b * productDensity k s y)

end JabinWang
