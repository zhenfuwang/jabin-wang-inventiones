import JabinWang.JFA.JointScore
import JabinWang.JFA.Kernel

/-!
# The JFA exponential estimate on phase space

Both Euclidean position space and compact additive groups with atomless
Haar measure are covered. A probability density may vanish.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped ENNReal

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {dx : Measure X} {dv : Measure V} [SigmaFinite dx] [SigmaFinite dv]
  {q : X × V → ℝ} {S : X × V → V} {K : X → X → V} {M : ℝ}

/-- Integrating out the velocity yields precisely the convolution with
the spatial density when the force depends on a difference. -/
theorem field_eq_spatial (hq : Density (dx.prod dv) q) (hK : BoundedForce K M) (x : X) :
    field (lawOfDensity (dx.prod dv) q) Prod.fst K x =
      ∫ y, (∫ v, q (y,v) ∂dv) • K x y ∂dx := by
  haveI := hq.probability
  have hi := hK.field_integrable (μ := lawOfDensity (dx.prod dv) q) measurable_fst x
  rw [lawOfDensity, integrable_withDensity_iff_integrable_smul' hq.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [field, lawOfDensity, integral_withDensity_eq_integral_toReal_smul
    hq.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_prod _ hi]
  simp only [ENNReal.toReal_ofReal (hq.nonneg _), integral_smul_const]

section Convolution

variable [AddCommGroup X] [MeasurableSingletonClass X] [MeasurableAdd X] [MeasurableNeg X]
  [MeasurableSub₂ X] [dx.IsAddLeftInvariant] [dx.IsNegInvariant] [NoAtoms dx]
  {k : X → V} {N : ℕ}

/-- Theorem 3 with an essentially bounded kernel, a weak velocity derivative
and the actual tensor-product density. The growth rate uses all real p ≥ 1. -/
theorem theorem3_kinetic (hn : 0 < N) (hq : Density (dx.prod dv) q)
    (hw : WeakVelocity dx dv q S) (hk : MemLp k ∞ dx) (h0 : k 0 = 0)
    (hfin : lpRate (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖) < ⊤)
    (hsmall : (eLpNorm k ∞ dx).toReal *
      (lpRate (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖)).toReal <
      1 / (8 * Real.exp 1 ^ 2)) :
    let μ := lawOfDensity (dx.prod dv) q
    let r := ratio (eLpNorm k ∞ dx).toReal (lpRate μ (fun z => ‖S z‖)).toReal
    let W := fun z : Fin N → X × V => productDensity N q z *
      Real.exp |remainder μ Prod.fst (fun x y => k (x-y)) S z|
    Integrable W (iid (dx.prod dv) N) ∧
      (∫ z, W z ∂iid (dx.prod dv) N) ≤ 5 + 6 * (r / (1 - r ^ 2)) ^ 2 := by
  haveI := hq.probability
  have hπ : Measure.QuasiMeasurePreserving Prod.fst (lawOfDensity (dx.prod dv) q) dx :=
    Measure.quasiMeasurePreserving_fst.mono_left (withDensity_absolutelyContinuous _ _)
  have hl := lpGrowth_of_rate hw.measurable.norm.aestronglyMeasurable hfin
  obtain ⟨hi,he⟩ := theorem3_ae hπ hn (hw.score_of_growth hq hl) hk h0 hfin hsmall
  rw [← hq.tensor_law N, (hq.tensor N).weighted] at hi
  rw [← hq.tensor_law N, (hq.tensor N).integral] at he
  exact ⟨hi,he⟩

end Convolution
end JabinWang.JFA
