import JabinWang.SingularReference
import JabinWang.SlabEquation

/-!
# The reference equation with the material derivative

Absorb the first-order drift into the material derivative. The
remaining transport term depends only on the density and the two
divergences, so no uniform bound on the external field is needed.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replace the time derivative by the sum of the time derivative and
the transport derivative, leaving the divergence terms unchanged. -/
noncomputable def materialEquation (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E)
    (R : ReferenceEquation (Cell d) E) : ReferenceEquation (Cell d) E :=
  { R with
    dt := fun q x => R.dt q x + ∑ j, ⟪R.drift q x, e j⟫ * (P q).grad j x
    drift := 0 }

variable {P Q : ℝ → InteractionFields (Cell d) d} {e : Fin d → E}
  {R : ReferenceEquation (Cell d) E} {r v a : ℝ → Cell d → ℝ} {σ t : ℝ}

/-- Joint measurability of the material derivative needs no velocity bound. -/
theorem materialEquation_time_measurable
    (ha : Measurable (Function.uncurry R.dt))
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)) :
    Measurable (Function.uncurry (materialEquation P e R).dt) :=
  ha.add (Finset.measurable_sum Finset.univ fun j _ =>
    (hd.inner (stronglyMeasurable_const (b := e j))).measurable.mul (hg j))

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K c M D : ℝ} {F : Cell d → E} {f : Cell d → ℝ}

/-- The spatial convolution for the mean divergence is jointly measurable. -/
theorem meanDivergence_measurable (hU : ∀ j, Measurable (U j))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)) :
    Measurable (Function.uncurry (meanDivergence U P)) := by
  have hsub : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1, z.1.2 - z.2)) := by
    fun_prop
  change Measurable (fun z : ℝ × Cell d =>
    ∑ j, ∫ y, U j y * (P z.1).grad j (z.2 - y) ∂torusVolume d)
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  have hm := ((hU j).comp (measurable_snd (α := ℝ × Cell d))).mul ((hg j).comp hsub)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The reference PDE on measurable Sobolev representatives, with all
first-order transport included in the material derivative. -/
theorem material_slab (h : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hq : SobolevFields P Q t M) (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hF : ExternalField F f e D) (hD : 0 ≤ D)
    (ha : Measurable (Function.uncurry a))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (heq : ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      a q x + ((∑ j, ⟪F x + meanVelocity W U r P e q x, e j⟫ * (P q).grad j x) +
        r q x * (f x + meanDivergence U P q x)) =
        σ * ∑ j, (P q).hess (finProdFinEquiv (j, j)) x) :
    let R := singularReference F f D W U r a P e
    SlabEquation r Q (materialEquation Q e R) e σ t := by
  intro R
  suffices hs : SlicedEquation r P (materialEquation Q e R) e σ t from
    hs.changeReference h.measurable hq.grad hq.hess (ae_of_all _ fun _ => ae_eq_refl _)
      hq.grad_eq hq.hess_eq
  have hdt := materialEquation_time_measurable (R := R) (e := e) ha
    (hk.drift_measurable hF h.measurable hg) hq.grad
  refine ⟨ae_of_all _ fun _ => ae_of_all _ fun _ => rfl, ?_, ?_, hdt,
    Finset.measurable_sum Finset.univ (fun j _ => hh (finProdFinEquiv (j, j))),
    (measurable_const.max (measurable_const.min hF.div_measurable)).comp measurable_snd,
    meanDivergence_measurable hk.vector_meas hg, ?_⟩
  · filter_upwards [heq, hq.grad_eq] with q hq' hgrad
    filter_upwards [hq', ae_all_iff.mpr hgrad, hF.boundedDiv_eq] with x hx hxg hf
    simpa [referenceTransport, materialEquation, R, singularReference, hxg, hf, add_assoc] using hx
  · obtain ⟨B, hB⟩ := hk.bounded_mean he h hM
    obtain ⟨C, hC⟩ := h.bounded_density_grad hM
    refine ⟨C * (D + B), ?_⟩
    filter_upwards [hB, hC] with q hqB hqC
    filter_upwards [hqC] with x hx
    have hdiv := (abs_add_le (boundedDiv f D x) (meanDivergence U P q x)).trans
      (add_le_add (boundedDiv_bound f hD x) (hqB x).2)
    simpa [referenceTransport, materialEquation, R, singularReference, abs_mul] using
      mul_le_mul hx.1 hdiv (abs_nonneg _) ((abs_nonneg _).trans hx.1)
  · intro j
    simp [materialEquation]

/-- Changing the density on a null set preserves the material equation.
Measurability of both densities is enough to transfer their slice-wise
agreement to the product measure. -/
theorem material_slab_congr (h : SlabEquation r Q (materialEquation Q e R) e σ t)
    (hr : Measurable (Function.uncurry r)) (hv : Measurable (Function.uncurry v))
    (hag : ∀ᵐ q ∂volume.restrict (Icc 0 t), v q =ᵐ[volume] r q) :
    SlabEquation v Q (materialEquation Q e R) e σ t := by
  have heq : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
      v z.1 z.2 = r z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hv hr)).mpr hag
  obtain ⟨B, hB⟩ := h.bounded
  refine ⟨h.trace, ?_, B, ?_⟩
  · filter_upwards [h.equation, heq] with z hz he
    simpa only [referenceTransport, he] using hz
  · filter_upwards [hB, heq] with z hz he
    simpa only [referenceTransport, he] using hz

end JabinWang
