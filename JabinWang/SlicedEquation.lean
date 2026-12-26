import JabinWang.SlabEquation

/-!
# The reference equation on Sobolev slices

The spatial weak derivatives may initially be chosen separately at each
time. State the PDE with iterated almost-everywhere quantifiers so that it
can be used before constructing jointly measurable derivatives. After
changing representatives, the identities hold for the product measure.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial trace, reference PDE and transport bound on almost every
slice. Joint measurability of the coefficients only involves scalar
functions, even if the drift takes values in an abstract inner product space. -/
structure SlicedEquation (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (R : ReferenceEquation (Cell d) E) (e : Fin d → E) (σ t : ℝ) : Prop where
  trace : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
    R.lap s x = ∑ j : Fin d, (P s).hess (finProdFinEquiv (j, j)) x
  equation : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
    R.dt s x + referenceTransport r P R e s x = σ * R.lap s x
  bounded : ∃ B : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
    |referenceTransport r P R e s x| ≤ B
  time : Measurable (Function.uncurry R.dt)
  lap : Measurable (Function.uncurry R.lap)
  divF : Measurable (Function.uncurry R.divF)
  divMean : Measurable (Function.uncurry R.divMean)
  drift : ∀ j, Measurable (fun z : ℝ × Cell d => ⟪R.drift z.1 z.2, e j⟫)

variable {r r' : ℝ → Cell d → ℝ} {P P' : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {e : Fin d → E} {σ t : ℝ}

/-- The PDE and the same transport bound hold for any jointly measurable
versions of the density and its first two spatial derivatives. Only equality
almost everywhere in space at almost every time is needed. -/
theorem SlicedEquation.changeReference (h : SlicedEquation r P R e σ t)
    (hm : Measurable (Function.uncurry r'))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P' z.1).grad j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P' z.1).hess k z.2))
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 t), r' s =ᵐ[volume] r s)
    (hgrad : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ j, (P' s).grad j =ᵐ[volume] (P s).grad j)
    (hhess : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ k, (P' s).hess k =ᵐ[volume] (P s).hess k) :
    SlabEquation r' P' R e σ t := by
  have ht : Measurable (Function.uncurry (referenceTransport r' P' R e)) :=
    (Finset.measurable_sum Finset.univ fun j _ => (h.drift j).mul (hg j)).add
      (hm.mul (h.divF.add h.divMean))
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      referenceTransport r' P' R e s x = referenceTransport r P R e s x := by
    filter_upwards [hr, hgrad] with s hs hs'
    filter_upwards [hs, ae_all_iff.mpr hs'] with x hx hx'
    simp only [referenceTransport, hx, hx']
  obtain ⟨B, hb⟩ := h.bounded
  refine ⟨?_, ?_, B, ?_⟩
  · have htr : Measurable (fun z : ℝ × Cell d =>
        ∑ j : Fin d, (P' z.1).hess (finProdFinEquiv (j, j)) z.2) :=
      Finset.measurable_sum _ fun _ _ => hh _
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.lap htr)).mpr ?_
    filter_upwards [h.trace, hhess] with s hs hs'
    filter_upwards [hs, ae_all_iff.mpr hs'] with x hx hx'
    exact hx.trans (Finset.sum_congr rfl fun j _ => (hx' (finProdFinEquiv (j, j))).symm)
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (h.time.add ht)
      (measurable_const.mul h.lap))).mpr ?_
    filter_upwards [h.equation, he] with s hs hs'
    filter_upwards [hs, hs'] with x hx hx'
    exact (congrArg (R.dt s x + ·) hx').trans hx
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (continuous_abs.measurable.comp ht) measurable_const)).mpr ?_
    filter_upwards [hb, he] with s hs hs'
    filter_upwards [hs, hs'] with x hx hx'
    exact (congrArg abs hx').trans_le hx

end JabinWang
