import JabinWang.TensorGradient
import JabinWang.MarginalFisher

/-!
# Fisher data for the reference tensor

The tensor of the original Sobolev densities has finite unweighted
gradient, with the same vacuum convention as the particle solution.
Its relative Fisher information is exactly zero.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {r v : ℝ → Cell d → ℝ} {t c M : ℝ}

theorem ReferenceVersion.tensor_probability (hv : ReferenceVersion r v t c)
    (ht : 0 ≤ t) (hm : Measurable (Function.uncurry r)) (N : ℕ) :
    ProbabilityData (tensorFlow N r) t := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) (he : v s =ᵐ[volume] r s) :
      (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ tensorFlow N r s x) ∧
      (∫ x, tensorFlow N r s x ∂Measure.pi fun _ => torusVolume d) = 1 := by
    have ha : v s =ᵐ[torusVolume d] r s := ae_restrict_of_ae he
    exact ⟨tensorFlow_nonneg N (ha.mono fun x hx => (hv.pos hs x).le.trans_eq hx),
      integral_productDensity N ((integral_congr_ae ha.symm).trans (hv.density s hs).2)⟩
  exact ⟨tensorFlow_measurable N hm, h 0 (left_mem_Icc.mpr ht) hv.initial,
    ((ae_restrict_mem measurableSet_Icc).and hv.agree).mono fun s hs => h s hs.1 hs.2⟩

theorem tensorGradient_fisher_eq (N : ℕ) (e : Fin d → E) (r : ℝ → Cell d → ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) :
    ‖tensorGradient N e r i z‖ ^ 2 / tensorFlow N r z.1 z.2 =
      tensorFlow N r z.1 z.2 * ‖canonicalScore N e r i z‖ ^ 2 := by
  rw [tensorGradient, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hz : tensorFlow N r z.1 z.2 = 0
  · simp [hz]
  · field_simp

theorem ScoreSlab.tensor (hs : ScoreSlab r t c M) (he : Orthonormal ℝ e) (hc : 0 < c) (ht : 0 ≤ t)
    (hv : ReferenceVersion r v t c) (N : ℕ) :
    GradientSlab (tensorFlow N r) (tensorGradient N e r) e t := by
  have hp := hv.tensor_probability ht hs.measurable N
  have hm (i : Fin N) : StronglyMeasurable (tensorGradient N e r i) :=
    hp.measurable.stronglyMeasurable.smul (canonicalScore_stronglyMeasurable e hs.measurable i)
  refine ⟨hp, ⟨fun i => (hm i).aestronglyMeasurable, fun i => ?_, fun i => ?_⟩,
    hs.toCanonicalPartials.tensor_joint he hc N⟩
  · exact ae_of_all _ fun z hz => by rw [tensorGradient, hz, zero_smul]
  · let L := (d : ℝ) * (M / c)
    simp_rw [tensorGradient_fisher_eq]
    have hb := (canonicalScore_stronglyMeasurable e hs.measurable i).norm
    refine (hp.integrable.mul_const (L ^ 2)).mono' ?_ ?_
    · simp only [sq]
      exact hp.measurable.aestronglyMeasurable.mul (hb.mul hb).aestronglyMeasurable
    · filter_upwards [hp.nonneg_prefix le_rfl, hs.bound he hc i] with z hz h
      rw [Real.norm_of_nonneg (mul_nonneg hz (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hz

theorem SobolevSlab.tensor (hs : SobolevSlab r
    (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (he : Orthonormal ℝ e) (hc : 0 < c) (ht : 0 ≤ t)
    (hv : ReferenceVersion r v t c) (N : ℕ) :
    GradientSlab (tensorFlow N r) (tensorGradient N e r) e t :=
  ScoreSlab.tensor (hs.score hM) he hc ht hv N

theorem tensor_fisher_zero (hp : ProbabilityData (tensorFlow N r) t) (e : Fin d → E) :
    fisherIntegral (tensorFlow N r) (tensorGradient N e r) e r t = 0 := by
  rw [fisherIntegral_coordinates hp, Finset.sum_eq_zero, zero_div]
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : tensorFlow N r z.1 z.2 = 0
  · simp [coordinateCost, fisherCost, hz]
  · simp [coordinateCost, fisherCost, tensorGradient, inv_smul_smul₀ hz]

end JabinWang
