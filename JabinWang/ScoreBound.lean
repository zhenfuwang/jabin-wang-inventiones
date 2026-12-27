import JabinWang.GradientSlab
import JabinWang.CompactFlux
import JabinWang.TorusSobolev

/-!
# Uniform bound on the canonical reference score

Work directly with the unmodified spatial weak derivatives. Their
essential bounds hold in configuration volume for each particle count
and use only the first-order size appearing in Theorem 1.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {r : ℝ → Cell d → ℝ} {t c σ M : ℝ}

theorem canonicalScore_stronglyMeasurable (e : Fin d → E)
    (hm : Measurable (Function.uncurry r)) (i : Fin N) :
    StronglyMeasurable (canonicalScore N e r i) := by
  let f := fun z : ℝ × (Fin N → Cell d) => (z.1, z.2 i)
  have hf : Measurable f := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  let b := fun j (z : ℝ × (Fin N → Cell d)) =>
    (canonicalGrad r z.1 j (z.2 i) / r z.1 (z.2 i)) • e j
  have hb (j) (_ : j ∈ Finset.univ) : StronglyMeasurable (b j) :=
    (((canonicalGrad_measurable hm j).div hm).comp hf).stronglyMeasurable.smul
      stronglyMeasurable_const
  have hs := Finset.stronglyMeasurable_sum Finset.univ hb
  have he : canonicalScore N e r i = ∑ j, b j := by
    funext z
    rw [Finset.sum_apply]
    rfl
  exact he.symm ▸ hs

/-- Exactly the slice information used in the weak product rule. -/
structure CanonicalPartials (r : ℝ → Cell d → ℝ) (t c : ℝ) : Prop where
  lower : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, c ≤ r s x
  spatial : ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable (r s) (torusVolume d) ∧
    ∀ j, Integrable (canonicalGrad r s j) (torusVolume d) ∧
      TorusPartial (r s) (canonicalGrad r s j) j

/-- A uniform first derivative bound suffices for Fisher projection.
The constant is kept fixed when restricting the time interval. -/
structure ScoreSlab (r : ℝ → Cell d → ℝ) (t c M : ℝ) : Prop extends CanonicalPartials r t c where
  measurable : Measurable (Function.uncurry r)
  nonneg : 0 ≤ M
  bounded : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d,
    ∀ j, |canonicalGrad r s j x| ≤ M

theorem ScoreSlab.prefix {s : ℝ} (hs : ScoreSlab r t c M) (hst : s ≤ t) :
    ScoreSlab r s c M :=
  ⟨⟨ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst) hs.lower,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst) hs.spatial⟩,
    hs.measurable, hs.nonneg,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst) hs.bounded⟩

theorem SobolevSlab.canonical_partials (hs : SobolevSlab r
    (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M) : CanonicalPartials r t c := by
  refine ⟨hs.lower.mono fun _ h => ae_restrict_of_ae h, ?_⟩
  filter_upwards [hs.spatial] with s h
  exact ⟨h.density.first.1, fun j => ⟨(h.grad j).first.1,
    (torusPartial_iff h.density (h.grad j)).mpr (h.weak.1 j)⟩⟩

theorem SobolevSlab.score (hs : SobolevSlab r
    (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M) (hM : 0 ≤ M) :
    ScoreSlab r t c (FirstOrder.size r t) :=
  ⟨hs.canonical_partials, hs.measurable, firstOrderSize_nonneg _ _ _,
    (hs.firstOrderSize_bound hM).mono fun _ h => h.mono fun _ hx => hx.2⟩

/-- The norm of the score vector can be bounded using the sum of
component bounds. This is the same constant as in the viscosity error. -/
theorem ScoreSlab.bound (he : Orthonormal ℝ e) (hc : 0 < c)
    (hs : ScoreSlab r t c M) (i : Fin N) :
    ∀ᵐ z ∂configurationMeasure (torusVolume d) N t,
      ‖canonicalScore N e r i z‖ ≤ d * (M / c) := by
  have hm := (canonicalScore_stronglyMeasurable e hs.measurable i).norm.measurable
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm measurable_const)).mpr ?_
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hs.bounded, hs.lower] with s hg hl
  have ha := (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving
  filter_upwards [ha.ae hg, ha.ae hl] with x hx hx'
  have hlo : c ≤ r s (x i) := hx'
  have hgrad (j : Fin d) : |canonicalGrad r s j (x i)| ≤ M := hx j
  change ‖∑ j, (canonicalGrad r s j (x i) / r s (x i)) • e j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hle (j : Fin d) (_ : j ∈ Finset.univ) :
      ‖(canonicalGrad r s j (x i) / r s (x i)) • e j‖ ≤ M / c := by
    rw [norm_smul, he.norm_eq_one, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (hc.trans_le hlo)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc hlo).trans
      (div_le_div_of_nonneg_right (hgrad j) hc.le)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_le_sum hle

theorem canonicalScore_bound (he : Orthonormal ℝ e) (hc : 0 < c)
    (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (i : Fin N) :
    ∀ᵐ z ∂configurationMeasure (torusVolume d) N t,
      ‖canonicalScore N e r i z‖ ≤ d * (FirstOrder.size r t / c) :=
  ScoreSlab.bound he hc (hs.score hM) i

theorem TorusReference.canonical_slab {P : Set ℝ} {κ : KernelDistribution d}
    {F : Cell d → E} {f : Cell d → ℝ}
    (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P) (ht : 0 < t)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (heq : CompactFluxEquation κ F r e σ t) :
    ∃ M, 0 ≤ M ∧ SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M := by
  have h := (hr.data hp).1
  have hq := (compactFlux_iff_spaceTime ht h hk hd he hF).mp heq
  exact h.slab ht.le (hq.toProducts ht.le h) 0 0

end JabinWang
