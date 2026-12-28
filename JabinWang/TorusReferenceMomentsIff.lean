import JabinWang.DensityLogCurvature
import JabinWang.TorusSobolevHessian
import JabinWang.MomentTorusRegularity
import JabinWang.SingularSobolev

/-!
# Comparison of the two reference hypotheses for a normalized density
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

/-- Quantitative converse to the regularity and curvature bounds.
Only the single Sobolev exponent in TorusReferenceData is needed for
the derivative witnesses. The curvature rate supplies the moments. -/
theorem TorusReferenceData.moments_of_first_order (hr : TorusReferenceData r T c)
    (hc : 0 < c) (hw : W1Reference r T c B C)
    (hm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, r t x ∂torusVolume d) = 1)
    (hR : curvatureRate r T ≠ ⊤) :
    MomentReference r T (scoreRateFromDensity d c B C)
      (logRateFromDensity d c B C (curvatureRate r T).toReal) := by
  obtain ⟨_,_,hsp⟩ := hr.spatial
  have hC := hw.gradient_nonneg
  refine ⟨hr.measurable,hr.periodic,hr.initial,
    hr.lower.mono fun _ h => h.mono fun _ hx => hc.le.trans hx,hm,?_,?_,
    scoreRateFromDensity_nonneg _ _ hc hC,
    logRateFromDensity_nonneg _ _ hc hC ENNReal.toReal_nonneg⟩
  · filter_upwards [hr.lower,hw.spatial,hsp] with t hl hu hv
    exact weighted_score_of_gradient hv.weak_hessian.gradient hC hu.canonical_cover
      hc (hu.cover_range hl)
  filter_upwards [hr.lower,hw.spatial,hsp,curvatureRate_growth hr.measurable hR]
    with t hl hu hv hg
  exact weighted_log_of_hessian hv.weak_hessian hC hu.canonical_cover hc
    (hu.cover_range hl) (fun j i => hessianLength_entry (canonicalHess r t)
      (finProdFinEquiv (j,i))) hg

theorem TorusReferenceData.moments (hr : TorusReferenceData r T c)
    (hc : 0 < c) (hm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, r t x ∂torusVolume d) = 1)
    (hR : curvatureRate r T ≠ ⊤) :
    ∃ G M, MomentReference r T G M := by
  obtain ⟨_,hw⟩ := SingularFlow.first_order hr
  exact ⟨_,_,hr.moments_of_first_order hc hw hm hR⟩

/-- On the unit torus the two weighted moment hypotheses are
equivalent to the positive Sobolev reference with finite curvature
rate, provided the mass is one. The curvature rate is part of the
displayed coefficient. The equivalence retains this uniformity in the exponent. -/
theorem momentReference_iff :
    (∃ G M, MomentReference r T G M) ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, r t x ∂torusVolume d) = 1) ∧
      ∃ c, 0 < c ∧ TorusReference r T c ∧ curvatureRate r T ≠ ⊤ := by
  constructor
  · rintro ⟨G,M,hr⟩
    exact ⟨hr.mass,_,densityFloor_pos _ _,hr.torus_reference,hr.curvature_finite⟩
  rintro ⟨hm,c,hc,hr,hR⟩
  exact (hr.data (referenceExponent_mem d)).1.moments hc hm hR

/-- With equation (2), the initial mass alone is enough. The equivalence
can also be stated with the componentwise norm used in Section 2.6. -/
theorem momentReference_iff_flux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : KernelDistribution d} {F : Cell d → E} {e : Fin d → E} {σ : ℝ}
    (hT : 0 ≤ T) (heq : CompactFluxEquation κ F r e σ T) :
    (∃ G M, MomentReference r T G M) ↔
      ∃ c, 0 < c ∧ TorusReferenceData r T c ∧ densityHessianSize r T ≠ ⊤ := by
  constructor
  · rintro ⟨G,M,hr⟩
    exact ⟨_,densityFloor_pos _ _,(hr.torus_reference.data (referenceExponent_mem d)).1,
      (curvatureRate_finite_iff hr.measurable).mp hr.curvature_finite⟩
  rintro ⟨c,hc,hr,hR⟩
  exact hr.moments hc ((heq.interior hT hr).mass hr)
    ((curvatureRate_finite_iff hr.measurable).mpr hR)
end JabinWang
