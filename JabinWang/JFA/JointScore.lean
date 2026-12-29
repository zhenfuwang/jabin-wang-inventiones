import JabinWang.JFA.WeakScore
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Velocity scores specified by a joint distributional derivative

Testing the joint weak derivative with a spatial multiplier and removing
the cutoff on phase space shows that its integral in velocity is zero
for almost every position. This avoids having to assume a common set of
good slices for all velocity test functions.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]
  {dx : Measure X} {dv : Measure V} [SigmaFinite dx] [SigmaFinite dv]
  {q g : X × V → ℝ} {S : X × V → V} {a : V}

theorem velocity_marginal_zero (hq : Integrable q (dx.prod dv)) (hg : Integrable g (dx.prod dv))
    (hw : WeakPartial (dx.prod dv) q g (0,a)) :
    ∀ᵐ x ∂dx, (∫ v, g (x,v) ∂dv) = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.integral_prod_left.locallyIntegrable
  intro φ hφ hc
  let b : X × V → ℝ := φ ∘ Prod.fst
  have hb : ContDiff ℝ ∞ b := hφ.comp contDiff_fst
  have hm := hb.continuous.aestronglyMeasurable (μ := dx.prod dv)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hq' := hq.bdd_mul hm ⟨B,fun z => hB z.1⟩
  have hg' := hg.bdd_mul hm ⟨B,fun z => hB z.1⟩
  have hw' : WeakPartial (dx.prod dv) (fun z => b z * q z) (fun z => b z * g z) (0,a) := by
    intro ψ hψ hψc
    have hd (z : X × V) : fderiv ℝ (b * ψ) z (0,a) = b z * fderiv ℝ ψ z (0,a) := by
      have he := ((hφ.differentiable (by simp) z.1).hasFDerivAt.comp z
        hasFDerivAt_fst).mul (hψ.differentiable (by simp) z).hasFDerivAt
      change HasFDerivAt (b * ψ) _ z at he
      rw [he.fderiv]
      simp [b]
    have h := hw (b * ψ) (hb.mul hψ) hψc.mul_left
    simp_rw [hd, Pi.mul_apply, ← mul_assoc, mul_comm _ (b _)] at h
    exact h
  have h := hw'.integral_zero hq' hg'
  rw [integral_prod _ hg'] at h
  simpa only [b, Function.comp_apply, integral_const_mul, smul_eq_mul] using h

/-- The joint weak velocity score of a density, with test functions
compactly supported in all variables. -/
structure JointVelocity (m : Measure (X × V)) (q : X × V → ℝ) (S : X × V → V) : Prop where
  measurable : Measurable S
  derivative : ∀ a : V, WeakPartial m q (fun z => q z * ⟪S z,a⟫) (0,a)

theorem JointVelocity.score (hw : JointVelocity (dx.prod dv) q S)
    (hq : Density (dx.prod dv) q) (hi : Integrable S (lawOfDensity (dx.prod dv) q)) :
    VelocityScore (lawOfDensity (dx.prod dv) q) Prod.fst S := by
  refine ⟨measurable_fst, hw.measurable, hi, ?_⟩
  rintro b hb ⟨C,hC⟩
  let e := stdOrthonormalBasis ℝ V
  let F (i : Fin (Module.finrank ℝ V)) (z : X × V) := q z * ⟪S z, e i⟫
  let u (i : Fin (Module.finrank ℝ V)) (z : X × V) := ⟪e i, b z.1⟫
  have hF (i) : Integrable (F i) (dx.prod dv) :=
    (hq.weighted _).mp (hi.inner_const _)
  have hu (i) : Integrable (fun z => u i z * F i z) (dx.prod dv) := by
    have hm : Measurable (u i) :=
      continuous_inner.measurable.comp (measurable_const.prodMk (hb.comp measurable_fst))
    refine (hF i).bdd_mul hm.aestronglyMeasurable ⟨‖e i‖ * C,fun z => ?_⟩
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have he (z : X × V) : q z * ⟪S z,b z.1⟫ = ∑ i, u i z * F i z := by
    rw [← e.sum_inner_mul_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold u F; ring
  rw [hq.integral]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => hu i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_prod _ (hu i)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [velocity_marginal_zero hq.integrable (hF i) (hw.derivative (e i))]
    with x hx
  simp only [u, integral_const_mul, hx, mul_zero,Pi.zero_apply]

theorem JointVelocity.score_of_growth {A : ℝ} (hw : JointVelocity (dx.prod dv) q S)
    (hq : Density (dx.prod dv) q)
    (hl : LpGrowth (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖) A) :
    VelocityScore (lawOfDensity (dx.prod dv) q) Prod.fst S := by
  haveI := hq.probability
  refine hw.score hq ((integrable_norm_iff hw.measurable.aestronglyMeasurable).mp ?_)
  simpa only [pow_one] using hl.integrable_pow (fun z => norm_nonneg _) 1

end JabinWang.JFA
