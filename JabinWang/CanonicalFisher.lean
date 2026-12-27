import JabinWang.ScoreDissipation
import JabinWang.MaterialComparison

/-!
# Relative Fisher information for the input densities

The clipped gradient representatives used for the comparison may be
replaced by the canonical spatial derivatives of the input reference.
The equality is with respect to the particle law on every prefix.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def canonicalScore (N : ℕ) (e : Fin d → E) (r : ℝ → Cell d → ℝ) :
    Fin N → ℝ × (Fin N → Cell d) → E :=
  referenceScore e r (kernelFields 0 0 (canonicalGrad r) 0)

/-- The integrated relative Fisher information per particle. -/
noncomputable def fisherIntegral (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : ℝ → Cell d → ℝ) : ℝ → ℝ :=
  relativeInformation (Measure.pi fun _ => torusVolume d) q
    (densityScore q w) (canonicalScore N e r)

variable {q : ℝ → (Fin N → Cell d) → ℝ} {v r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {M c s t : ℝ}

theorem SobolevReference.canonical_score
    (h : SobolevReference r v (kernelFields W U (canonicalGrad r) (canonicalHess r)) Q R t c M)
    (hm : Measurable (Function.uncurry r)) (q : ℝ → (Fin N → Cell d) → ℝ)
    (hs : s ∈ Icc 0 t) (e : Fin d → E) (i : Fin N) :
    referenceScore e v Q i =ᵐ[particleLaw (Measure.pi fun _ => torusVolume d) q s]
      canonicalScore N e r i := by
  let μ := (volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d))
  have hv : ∀ᵐ z ∂μ, v z.1 z.2 = r z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.slab.measurable hm)).mpr h.agree
  have hg : ∀ᵐ z ∂μ, ∀ k, (Q z.1).grad k z.2 = canonicalGrad r z.1 k z.2 := by
    rw [ae_all_iff]
    intro k
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (h.fields.grad k)
      (canonicalGrad_measurable hm k))).mpr ?_
    exact h.fields.grad_eq.mono fun a ha => ha k
  filter_upwards [particleLaw_ae_timePosition q hs hv, particleLaw_ae_timePosition q hs hg]
    with z hz hzg
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (Q z.1).grad k (z.2 i) = canonicalGrad r z.1 k (z.2 i) := hzg i k
  have ha : v z.1 (z.2 i) = r z.1 (z.2 i) := hz i
  simp only [he, ha, kernelFields]

theorem SobolevReference.fisher_eq
    (h : SobolevReference r v (kernelFields W U (canonicalGrad r) (canonicalHess r)) Q R t c M)
    (hm : Measurable (Function.uncurry r)) (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (hs : s ∈ Icc 0 t) :
    fisherIntegral q w e r s = relativeInformation (Measure.pi fun _ => torusVolume d) q
      (densityScore q w) (referenceScore e v Q) s := by
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_)
  filter_upwards [h.canonical_score hm q hs e i] with z hz
  simp only [Pi.sub_apply, hz]

theorem fisherIntegral_nonneg (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ) (s : ℝ) :
    0 ≤ fisherIntegral q w e r s := relativeInformation_nonneg _ _ _ _ _

end JabinWang
