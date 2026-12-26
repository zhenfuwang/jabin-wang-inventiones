import JabinWang.MeanDuality
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From a weak density gradient to the particle score

The quotient of the weak gradient by the density is chosen to be zero
on the vacuum. The weighted square norm recovers the Fisher integral,
and the vanishing of the gradient on the vacuum recovers the weak
integration by parts identity for the score.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logarithmic gradient, extended by zero where the density vanishes. -/
noncomputable def densityScore (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (i : Fin N)
    (z : ℝ × (Fin N → Cell d)) : E :=
  (ρ z.1 z.2)⁻¹ • w i z

/-- Spatial weak derivatives against one-particle periodic tests, with
finite integrated Fisher information on the time interval. The vacuum
condition makes explicit the convention for the Fisher quotient at zero. -/
structure FisherGradient (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (s : ℝ) : Prop where
  measurable : ∀ i, AEStronglyMeasurable (w i)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  vacuum : ∀ i, ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod
    (Measure.pi fun _ : Fin N => torusVolume d), ρ z.1 z.2 = 0 → w i z = 0
  fisher : ∀ i, Integrable (fun z => ‖w i z‖ ^ 2 / ρ z.1 z.2)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  weak : ∀ i j (φ : ℝ × Cell d → ℝ), ContDiff ℝ ∞ φ → SpacePeriodic φ →
    (∫ z, ρ z.1 z.2 * spacePartial j φ (timePosition i z)
      ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)) =
    -(∫ z, ⟪w i z, e j⟫ * φ (timePosition i z)
      ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))

variable {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {s : ℝ}

private theorem densityScore_sq (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (i : Fin N) (z : ℝ × (Fin N → Cell d)) :
    ρ z.1 z.2 * ‖densityScore ρ w i z‖ ^ 2 = ‖w i z‖ ^ 2 / ρ z.1 z.2 := by
  rw [densityScore, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hz : ρ z.1 z.2 = 0
  · simp [hz]
  · field_simp

/-- The integrated energy of the quotient agrees exactly with the sum
of the Fisher integrals in the unweighted variables. -/
theorem scoreEnergy_densityScore (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) :
    scoreEnergy (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (densityScore ρ w) =
      ∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2
        ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d) := by
  have hw : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    hm.ennreal_ofReal
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, densityScore_sq]

/-- Finite Fisher information and the weak gradient identity give an
L² score satisfying the coordinate test identity under the particle law. -/
theorem FisherGradient.score (h : FisherGradient ρ w e s)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    (∀ i, MemLp (densityScore ρ w i) 2 μ) ∧ CoordinateScore μ (densityScore ρ w) e := by
  let m := (volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ : Fin N => torusVolume d)
  have hw : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    hm.ennreal_ofReal
  have hfin : ∀ᵐ z ∂m, ENNReal.ofReal (ρ z.1 z.2) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  intro μ
  constructor
  · intro i
    have hscore : AEStronglyMeasurable (densityScore ρ w i) m :=
      hm.inv.aestronglyMeasurable.smul (h.measurable i)
    have hac : μ ≪ m := withDensity_absolutelyContinuous _ _
    apply (memLp_two_iff_integrable_sq_norm (hscore.mono_ac hac)).mpr
    apply (integrable_withDensity_iff_integrable_smul' hw hfin).mpr
    simpa only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, densityScore_sq] using h.fisher i
  · intro i j φ hd hpφ
    unfold μ particleLaw
    rw [integral_withDensity_eq_integral_toReal_smul hw hfin,
      integral_withDensity_eq_integral_toReal_smul hw hfin]
    simp only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul]
    rw [h.weak i j φ hd hpφ]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [h.vacuum i] with z hz
    by_cases hz' : ρ z.1 z.2 = 0
    · simp [hz', hz hz']
    · rw [densityScore, real_inner_smul_left, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz',
        one_mul]

end JabinWang
