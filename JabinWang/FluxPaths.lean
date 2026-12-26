import JabinWang.PeriodicSource
import JabinWang.TorusReferenceData
import JabinWang.SobolevReference
import JabinWang.ReflectedFields

/-!
# Almost everywhere time paths of the reference density

Recover the primitive of the source at fixed spatial points. The initial
value is kept separately when transferring this identity back from the
continuous representative to the original measurable lift.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {E : Type*} {P Q : ℝ → InteractionFields (Cell d) d}
  {r v : ℝ → Cell d → ℝ} {R : ReferenceEquation (Cell d) E} {t c M : ℝ}

theorem SobolevReference.ae_paths (h : SobolevReference r v P Q R t c M)
    (ht : 0 < t) (hm : Measurable (Function.uncurry r))
    (hi : LocallyIntegrable (Function.uncurry R.dt)
      ((volume.restrict (Icc 0 t)).prod volume)) :
    ∀ᵐ x ∂torusVolume d, ∀ᵐ s ∂volume.restrict (Icc 0 t),
      r s x = r 0 x + ∫ q in (0 : ℝ)..s, R.dt q x := by
  have hb := h.equation.balance ht h.slab.continuous h.slab.bounded hi
  have hp := hb.paths ht h.slab.continuous h.slab.bounded hi
  have he : ∀ᵐ x ∂volume, ∀ᵐ s ∂volume.restrict (Icc 0 t), v s x = r s x :=
    (Measure.ae_ae_comm (p := fun s x => v s x = r s x)
      (measurableSet_eq_fun h.slab.measurable hm)).mp h.agree
  apply ae_restrict_of_ae
  filter_upwards [hp, he, h.initial] with x hx heq h₀
  filter_upwards [heq, ae_restrict_mem measurableSet_Icc] with s hs hst
  rw [← hs, hx.2 s hst, h₀]

theorem TorusReferenceData.integrable (hr : TorusReferenceData r t c) :
    Integrable (Function.uncurry r) ((volume.restrict (Icc 0 t)).prod (torusVolume d)) := by
  obtain ⟨M, _, h⟩ := hr.spatial
  have hm := hr.measurable.stronglyMeasurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨h.mono fun _ hs => hs.1.first.1, ?_⟩
  refine (integrable_const M).mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [h] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hs.1.first.2

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {e : Fin d → E} {K σ : ℝ}

/-- A continuous representative, including the endpoints, follows from
the scalar flux equation alone. No particle law or higher Hessian
moments are needed. The time derivative is integrable on the cell. -/
theorem TorusFluxEquation.representative (h : TorusFluxEquation κ F r e σ t)
    (ht : 0 < t) (hr : TorusReferenceData r t c) (hk : KernelSplit κ W U K)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    let D := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r D e σ
    let S := singularReference F f (divergenceSize f) W U r a D e
    ∃ M v Q, SobolevSlab r D t c M ∧ SobolevReference r v D Q S t c M ∧
      Integrable (Function.uncurry a) ((volume.restrict (Icc 0 t)).prod (torusVolume d)) ∧
      LocallyIntegrable (Function.uncurry a) ((volume.restrict (Icc 0 t)).prod volume) := by
  intro D a S
  obtain ⟨M, hM, hs⟩ := hr.slab ht.le h W U
  have hi := integrable_of_integral_eq_one hr.initial
  have htime := (torusFlux_iff_referenceTime ht.le hk hs he hF hr.periodic hi).mp h
  have hg := canonicalGrad_measurable hr.measurable
  have hh := canonicalHess_measurable hr.measurable
  have hm : Measurable (Function.uncurry a) :=
    hk.measurable_source hF.distributional.externalField hr.measurable hg hh
  have ha := hk.splitSource_integrable hs hM he hF hg hh σ
  have hp : ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ b : Fin d → ℤ,
      Function.Periodic (a q) (fun j => (b j : ℝ)) := by
    filter_upwards [hs.spatial, hk.source_eq (F := F) (f := f) (e := e) (σ := σ) hs]
      with q hq heq
    rw [show a q = _ from heq]
    exact (hk.source_slice hq he hF σ).1
  have hl := locallyIntegrable_of_cell_product hm hp ha
  obtain ⟨v, Q, hv⟩ := hs.representative (R := S) ht hM (htime.split ht.le hk hs) hm
    (periodic_locallyIntegrable hr.periodic hi) hl
  exact ⟨M, v, Q, hs, hv, ha, hl⟩

end JabinWang
