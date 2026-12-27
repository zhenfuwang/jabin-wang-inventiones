import JabinWang.FairSign
import JabinWang.Partition
import JabinWang.GaussianTransform
import JabinWang.SignProfile

/-!
# A one-dimensional Gaussian integral for the sign partition function
-/

namespace JabinWang
open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {N : ℕ}

omit [MeasurableSpace X] in
theorem meanInteraction_rank (φ : X → ℝ) (b : ℝ) (x : Fin N → X) :
    meanInteraction (rankInteraction b φ) x = b / N * tensorSum N φ x ^ 2 := by
  simp only [rankInteraction,meanInteraction,pairSum,tensorSum,← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

theorem FairSign.sample_mgf (h : FairSign μ φ) (N : ℕ) (t : ℝ) :
    (∫ x, exp (t * tensorSum N φ x) ∂Measure.pi fun _ => μ) = cosh t ^ N := by
  have he : (∫ x, exp (t * φ x) ∂μ) = cosh t := by
    simpa [Real.cosh_eq] using h.average (fun u => exp (t * u))
  simp only [tensorSum,Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun y => exp (t * φ y)),he,Fintype.card_fin]

theorem FairSign.partition_gaussian (h : FairSign μ φ) (hN : 0 < N) (hb : 0 ≤ b) :
    Integrable (signProfile b N) volume ∧
      (∫ t, signProfile b N t) = √π * partitionFunction μ (rankInteraction b φ) N := by
  let c := 2 * √(b / N)
  let f := fun x => c * tensorSum N φ x
  have hf : BoundedObservable f := (h.observable.tensorSum N).const_mul c
  have ht (t : ℝ) : exp (-t ^ 2) * (∫ x, exp (t * f x) ∂Measure.pi fun _ => μ) =
      signProfile b N t := by
    simp only [f,← mul_assoc,h.sample_mgf,signProfile,c]
  have hx (x : Fin N → X) : f x ^ 2 / 4 = meanInteraction (rankInteraction b φ) x := by
    rw [meanInteraction_rank]
    unfold f c
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [partitionFunction_eq hN (h.rank_measurable b)]
  have hu := gaussian_transform hf (Measure.pi fun _ => μ)
  simp_rw [ht,hx] at hu
  exact hu

end JabinWang
