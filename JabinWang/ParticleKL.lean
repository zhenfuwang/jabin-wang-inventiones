import JabinWang.DensityKL
import JabinWang.LogProduct
import JabinWang.Theorem1

/-!
# Relative entropy per particle, including infinite values

The reference law is the tensor product in (11). A bounded logarithm
makes finiteness independent of the choice between this reference and
the uniform law. All formulas allow zeros in the joint density.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {N : ℕ}
  {p p' : (Fin N → X) → ℝ} {a a' : X → ℝ}

/-- Equation (11) as a normalized KL divergence. -/
noncomputable def particleKL (ν : Measure X) (p : (Fin N → X) → ℝ) (a : X → ℝ) : ℝ≥0∞ :=
  densityKL (Measure.pi fun _ => ν) p (productDensity N a) / N

variable [IsProbabilityMeasure ν]

theorem particleKL_congr (hp : p =ᵐ[Measure.pi (fun _ => ν)] p') (ha : a =ᵐ[ν] a') :
    particleKL ν p a = particleKL ν p' a' := by
  have he (i : Fin N) : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => ν), a (x i) = a' (x i) :=
    (measurePreserving_eval (fun _ : Fin N => ν) i).quasiMeasurePreserving.ae ha
  have hu : productDensity N a =ᵐ[Measure.pi (fun _ => ν)] productDensity N a' := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [productDensity, hx]
  unfold particleKL
  rw [densityKL_congr hp hu]

/-- Equation (11) detects independence with the prescribed common marginal. -/
theorem particleKL_eq_zero_iff
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => ν) = 1)
    (ha : ∀ᵐ x ∂ν, 0 ≤ a x) (hn : ∫ x, a x ∂ν = 1) :
    particleKL ν p a = 0 ↔ p =ᵐ[Measure.pi (fun _ => ν)] productDensity N a := by
  have he (i : Fin N) : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => ν), 0 ≤ a (x i) :=
    (measurePreserving_eval (fun _ : Fin N => ν) i).quasiMeasurePreserving.ae ha
  have hprod : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 ≤ productDensity N a x :=
    (ae_all_iff.mpr he).mono fun _ hx => Finset.prod_nonneg fun i _ => hx i
  rw [particleKL, ENNReal.div_eq_zero_iff, or_iff_left (ENNReal.natCast_ne_top N),
    densityKL_eq_zero_iff hp hprod hm (integral_productDensity _ hn)]

theorem particleKL_formula (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => ν) = 1)
    (ha : ∀ᵐ y ∂ν, 0 < a y) (hn : ∫ y, a y ∂ν = 1) :
    (particleKL ν p a ≠ ∞ ↔
      Integrable (fun x => p x * Real.log (p x / productDensity N a x)) (Measure.pi fun _ => ν)) ∧
    (particleKL ν p a).toReal = particleEntropy ν p a := by
  have he (i : Fin N) : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => ν), 0 < a (x i) :=
    (measurePreserving_eval (fun _ : Fin N => ν) i).quasiMeasurePreserving.ae ha
  have hprod : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < productDensity N a x :=
    (ae_all_iff.mpr he).mono fun x hx => Finset.prod_pos fun i _ => hx i
  have h := densityKL_formula hp hprod hm (integral_productDensity _ hn)
  unfold particleKL
  constructor
  · rw [← h.1, Ne, ENNReal.div_eq_top]
    simp [hN.ne']
  · rw [ENNReal.toReal_div, h.2, ENNReal.toReal_natCast]
    rfl

theorem particleKL_finite_iff {B : ℝ} (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => ν) = 1)
    (ha : ∀ y, 0 < a y) (hn : ∫ y, a y ∂ν = 1) (hma : Measurable a)
    (hb : ∀ y, ‖Real.log (a y)‖ ≤ B) :
    particleKL ν p a ≠ ∞ ↔ absoluteKL (Measure.pi fun _ => ν) p ≠ ∞ := by
  rw [(particleKL_formula hN hp hm (ae_of_all _ ha) hn).1, (absoluteKL_formula hp hm).1]
  let L := fun x => Real.log (productDensity N a x)
  have hl : MemLp L ∞ (Measure.pi fun _ => ν) := by
    refine memLp_top_of_bound (measurable_productDensity N hma).log.aestronglyMeasurable
      (N * B) (ae_of_all _ fun x => ?_)
    rw [show L x = _ from log_productDensity (fun i => ha (x i))]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hb (x i)).trans_eq (by simp))
  have hi : Integrable (fun x => p x * L x) (Measure.pi fun _ => ν) :=
    (integrable_of_integral_eq_one hm).mul_of_top_left hl
  have he (x) : p x * Real.log (p x / productDensity N a x) = p x * Real.log (p x) - p x * L x := by
    by_cases hx : p x = 0
    · simp [hx]
    have ht : 0 < productDensity N a x := Finset.prod_pos fun i _ => ha (x i)
    rw [Real.log_div hx ht.ne', mul_sub]
  constructor
  · intro h
    exact (h.add hi).congr (ae_of_all _ fun x => by simp only [Pi.add_apply, he, sub_add_cancel])
  · intro h
    exact (h.sub hi).congr (ae_of_all _ fun x => (he x).symm)

end JabinWang
