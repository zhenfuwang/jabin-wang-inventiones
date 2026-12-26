import JabinWang.FluxPaths
import JabinWang.SpaceTimeFlux
import JabinWang.TimePathTest

/-!
# Equivalence of space-time and product tests for equation (2)

For the reverse implication, use the time primitive on almost every
spatial path, then integrate by parts in space on each good time slice.
A single set of good times works for all spatial tests on that slice.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {F : Cell d → E} {f : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {e : Fin d → E} {t c σ : ℝ}

/-- Product tests suffice even for a time-dependent, spatially periodic
test that cannot be written as a finite sum of products. -/
theorem torusFlux_iff_spaceTime (ht : 0 < t) (hr : TorusReferenceData r t c)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    TorusFluxEquation κ F r e σ t ↔ SpaceTimeFluxEquation κ F r e σ t := by
  refine ⟨fun h φ hφ hp hend => ?_, fun h => h.toProducts ht.le hr⟩
  have hk := kernelSplit_chosen hκ hκ'
  obtain ⟨M, v, Q, hs, hv, ha, hl⟩ := h.representative ht hr hk he hF
  have hpath := hv.ae_paths ht hr.measurable hl
  have hi := integrable_of_integral_eq_one hr.initial
  unfold FluxTestIdentity
  rw [timePath_test ht.le hi hr.integrable ha hpath hφ hend]
  apply congrArg Neg.neg
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht.le, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hs.spatial, hk.source_eq (F := F) (f := f) (e := e) (σ := σ) hs]
    with q hq heq
  have hψ : PeriodicTest (fun x => φ (q, x)) := by
    refine ⟨hφ.comp (contDiff_const.prodMk contDiff_id), fun b x => ?_⟩
    simpa only [Prod.mk_add_mk, add_zero] using hp b (q, x)
  rw [heq, hk.source_pairing hq he hF σ hψ]

end JabinWang
