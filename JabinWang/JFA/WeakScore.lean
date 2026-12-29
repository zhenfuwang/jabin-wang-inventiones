import JabinWang.JFA.ScoreMoments
import JabinWang.JFA.VelocityCutoff
import JabinWang.DensityImage

/-!
# The spatial cancellation from the weak velocity derivative

The base measure can be infinite. The weak equation uses the product f S,
so the logarithmic score S is only determined where f is positive.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {f : Z → ℝ}

/-- A nonnegative representative of a probability density. -/
structure Density (m : Measure Z) (f : Z → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  mass : ∫ z, f z ∂m = 1

namespace Density

variable (hf : Density m f)
include hf

theorem ae_nonneg : ∀ᵐ z ∂m, 0 ≤ f z := ae_of_all _ hf.nonneg

theorem integrable : Integrable f m := integrable_of_integral_eq_one hf.mass

theorem probability : IsProbabilityMeasure (lawOfDensity m f) :=
  lawOfDensity_probability hf.ae_nonneg hf.mass

theorem integral (g : Z → ℝ) :
    (∫ z, g z ∂lawOfDensity m f) = ∫ z, f z * g z ∂m :=
  density_integral hf.measurable hf.ae_nonneg g

theorem weighted (g : Z → ℝ) :
    Integrable g (lawOfDensity m f) ↔ Integrable (fun z => f z * g z) m :=
  density_integrable hf.measurable hf.ae_nonneg g

theorem tensor [SigmaFinite m] (N : ℕ) : Density (iid m N) (productDensity N f) :=
  ⟨measurable_productDensity _ hf.measurable, productDensity_nonneg _ hf.nonneg,
    integral_productDensity _ hf.mass⟩

theorem tensor_law [SigmaFinite m] (N : ℕ) :
    lawOfDensity (iid m N) (productDensity N f) = iid (lawOfDensity m f) N :=
  withDensity_productDensity N hf.nonneg hf.measurable hf.mass

end Density

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- The distributional identity ∇ᵥ f = f S on almost every velocity fiber.
No integration by parts against a noncompact test is part of this definition. -/
structure WeakVelocity (dx : Measure X) (dv : Measure V) (f : X × V → ℝ)
    (S : X × V → V) : Prop where
  measurable : Measurable S
  derivative : ∀ᵐ x ∂dx, ∀ a : V,
    WeakPartial dv (fun v => f (x,v)) (fun v => f (x,v) * ⟪S (x,v),a⟫) a

variable [BorelSpace V] [FiniteDimensional ℝ V]
  {dx : Measure X} {dv : Measure V} [SigmaFinite dx] [SigmaFinite dv]
  {q : X × V → ℝ} {S : X × V → V} {M A δ θ : ℝ}
  (hq : Density (dx.prod dv) q) (hw : WeakVelocity dx dv q S)

include hq hw

theorem WeakVelocity.score (hi : Integrable S (lawOfDensity (dx.prod dv) q)) :
    VelocityScore (lawOfDensity (dx.prod dv) q) Prod.fst S := by
  refine ⟨measurable_fst, hw.measurable, hi, ?_⟩
  rintro b hb ⟨C,hC⟩
  have hm : Measurable (fun z => ⟪S z,b z.1⟫) :=
    continuous_inner.measurable.comp (hw.measurable.prodMk (hb.comp measurable_fst))
  have hbi : Integrable (fun z => ⟪S z,b z.1⟫) (lawOfDensity (dx.prod dv) q) := by
    refine (hi.norm.mul_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hint := (hq.weighted _).mp hbi
  rw [hq.integral, integral_prod _ hint]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hw.derivative,hq.integrable.prod_right_ae,hint.prod_right_ae] with x hx hx' hi'
  exact (hx (b x)).integral_zero hx' hi'

theorem WeakVelocity.score_of_growth
    (hl : LpGrowth (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖) A) :
    VelocityScore (lawOfDensity (dx.prod dv) q) Prod.fst S := by
  haveI := hq.probability
  refine score hq hw ((integrable_norm_iff hw.measurable.aestronglyMeasurable).mp ?_)
  simpa only [pow_one] using hl.integrable_pow (fun z => norm_nonneg _) 1

theorem WeakVelocity.score_of_exponential
    (he : ExponentialBound (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖) δ θ) :
    VelocityScore (lawOfDensity (dx.prod dv) q) Prod.fst S := by
  haveI := hq.probability
  exact score_of_growth hq hw he.growth

/-- Theorem 3 in density notation, with the product Lebesgue (or Haar)
measure displayed explicitly. Only the first weak velocity derivative is used. -/
theorem theorem3_density {N : ℕ} (hn : 0 < N) {K : X → X → V} (hK : BoundedForce K M)
    (hfin : lpRate (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖) < ⊤)
    (hsmall : M * (lpRate (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖)).toReal <
      1 / (8 * Real.exp 1 ^ 2)) :
    let μ := lawOfDensity (dx.prod dv) q
    let r := ratio M (lpRate μ (fun z => ‖S z‖)).toReal
    let W := fun z : Fin N → X × V => productDensity N q z *
      Real.exp |remainder μ Prod.fst K S z|
    Integrable W (iid (dx.prod dv) N) ∧
      (∫ z, W z ∂iid (dx.prod dv) N) ≤ 5 + 6 * (r / (1 - r ^ 2)) ^ 2 := by
  haveI := hq.probability
  have hl := lpGrowth_of_rate hw.measurable.norm.aestronglyMeasurable hfin
  have he := theorem3 hK (hw.score_of_growth hq hl) hn hfin hsmall
  rw [← hq.tensor_law N, (hq.tensor N).weighted, (hq.tensor N).integral] at he
  exact he

end JabinWang.JFA
