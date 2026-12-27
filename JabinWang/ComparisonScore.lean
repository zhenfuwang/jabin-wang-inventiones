import JabinWang.ComparisonEndpoint
import JabinWang.FisherVersion

/-!
# Identification of the reference score at particle positions
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s ξ θ β K G B c M ξ η : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

open FirstOrder

variable {T : ℝ}

theorem score_eq (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hm : Measurable (Function.uncurry r)) (q : ℝ → (Fin N → Cell d) → ℝ)
    (hs : s ∈ Icc 0 T) (e : Fin d → E) (i : Fin N) :
    sample e (quotientGradient p (spatialGradient p)) i =ᵐ[particleLaw (jointVolume N d) q s]
      canonicalScore N e r i := by
  let μ := (volume.restrict (Icc 0 T)).prod (volume : Measure (Cell d))
  have hv : ∀ᵐ z ∂μ, p z = r z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hp.continuous.measurable hm)).mpr hp.agree
  have hg : ∀ᵐ z ∂μ, ∀ k, spatialGradient p z.1 k z.2 = canonicalGrad r z.1 k z.2 := by
    rw [ae_all_iff]
    intro k
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((hp.regular hC).measurable k)
      (canonicalGrad_measurable hm k))).mpr ?_
    exact (gradient_eq hp hC).mono fun _ ha => ha k
  filter_upwards [particleLaw_ae_timePosition q hs hv, particleLaw_ae_timePosition q hs hg]
    with z hz hzg
  simp only [sample, gradientVector, canonicalScore, referenceScore]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : spatialGradient p z.1 k (z.2 i) = canonicalGrad r z.1 k (z.2 i) := hzg i k
  have ha : p (z.1, z.2 i) = r z.1 (z.2 i) := hz i
  simp only [quotientGradient, timePosition, he, ha, kernelFields]

theorem retained_eq (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hm : Measurable (Function.uncurry r)) (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (hs : s ∈ Icc 0 T) (e : Fin d → E)
    (ξ θ : ℝ) :
    retained q w e p (spatialGradient p) ξ θ s =
      (ξ - θ / 2) * fisherIntegral q w e r s := by
  refine congrArg ((ξ - θ / 2) * ·) (congrArg (· / (N : ℝ))
    (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_))
  filter_upwards [score_eq hp hC hm q hs e i] with z hz
  simp only [Pi.sub_apply, hz]

theorem Terminal.fisher (h : Terminal q w f κ τ T)
    (hv : ParticleVersion ρ q T) (hT : 0 ≤ T) (hq : ∀ a x, 0 ≤ q a x)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (hm : Measurable (Function.uncurry r)) (he : Orthonormal ℝ e) :
    RelativeFisherData ρ w e r T := by
  have ht := right_mem_Icc.mpr hT
  have hb := sample_mem ((hp.regular hC).score hc T) he h.probability ht
  exact hv.relative_fisher hT hq h.score
    (fun i => (hb i).ae_eq (score_eq hp hC hm q ht e i))

end RoughReference

end JabinWang
