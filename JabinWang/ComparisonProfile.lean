import JabinWang.ComparisonResidual
import JabinWang.InviscidSmoothLog
import JabinWang.SmoothReferenceTime

/-!
# Classical comparison profiles without a reference equation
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
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

/-- The density and gradient bounds are uniform over the approximation.
Higher derivatives need only be continuous on compact sets. -/
structure Profile (r : ℝ → Cell d → ℝ) (c G : ℝ) : Prop where
  test : Test (Function.uncurry r)
  positive : 0 < c
  lower : ∀ s x, c ≤ r s x
  mass : ∀ s, (∫ x, r s x ∂torusVolume d) = 1
  nonneg : 0 ≤ G
  gradient : ∀ s j x, |cellPartial j (r s) x| ≤ G

noncomputable def fields (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) : ℝ → InteractionFields (Cell d) d :=
  kernelFields W U (fun a => (classicalFields r a).grad) (fun a => (classicalFields r a).hess)

noncomputable def velocityData (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) :
    ReferenceEquation (Cell d) E :=
  singularReference F f (divergenceSize f) W U r (fun a x => deriv (fun b => r b x) a)
    (fields W U r) e

namespace Profile

theorem pos (h : Profile r c G) (a x) : 0 < r a x := h.positive.trans_le (h.lower a x)

theorem smooth (h : Profile r c G) (t) : SmoothReference r t c := by
  refine ⟨h.test.smooth, ?_, fun a _ => h.lower a, fun a _ => h.mass a⟩
  intro a b x
  simpa [Function.uncurry] using h.test.periodic b (a,x)

theorem slice (h : Profile r c G) (a) : PeriodicTest (r a) := (h.smooth 0).slice a

theorem grad (h : Profile r c G) (W U) (j : Fin d) :
    Measurable (fun z : ℝ × Cell d => (fields W U r z.1).grad j z.2) :=
  (smooth_cell_partial h.test.smooth j).continuous.measurable

theorem slab (h : Profile r c G) (W U) (t : ℝ) :
    ∃ M, 0 ≤ M ∧ SobolevSlab r (fields W U r) t c M := by
  obtain ⟨M, hM, hs⟩ := SmoothReference.spatial_of_slices t h.test.smooth h.slice
  refine ⟨M, hM, h.test.smooth.continuous.measurable, hs.mono fun a ha => ?_,
    ae_of_all _ fun a => ae_of_all _ (h.lower a), ae_of_all _ h.mass⟩
  exact ⟨ha.density, ha.grad, ha.hess, ha.weak.1, ha.weak.2⟩

theorem bounds (h : Profile r c G) (hk : KernelSplit κ W U K) (a) :
    (fields W U r a).FirstOrderBounds K G :=
  ⟨translatedMatrix_measurable hk.matrix_meas, translatedMatrix_bound hk.matrix_bound,
    fun j => (hk.vector_meas j).comp (measurable_fst.sub measurable_snd),
    fun j x y => hk.vector_bound j (x-y), h.gradient a⟩

theorem time (h : Profile r c G) (ht : 0 ≤ t) :
    ReferenceTimeEquation r (fun a x => deriv (fun b => r b x) a) t := by
  have hr := h.smooth t
  refine ((hr.time_equation ht (g := fun a x => deriv (fun b => r b x) a)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl))).toCover ht (hr.periodic 0)
    (hr.slice 0).integrable (ae_of_all _ fun a => ⟨hr.periodic a, (hr.slice a).integrable⟩) ?_
  apply ae_of_all
  intro a
  have hc : Continuous (fun x => deriv (fun b => r b x) a) :=
    (continuous_time_deriv hr.smooth).comp (continuous_const.prodMk continuous_id)
  refine ⟨?_, ?_⟩
  · intro b x
    exact congrArg (fun g : ℝ → ℝ => deriv g a) (funext fun s => hr.periodic s b x)
  · obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : Cell d)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable L ?_
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
    exact hL x ⟨fun i => (hx i (mem_univ _)).1, fun i => (hx i (mem_univ _)).2.le⟩

theorem time_integrable (h : Profile r c G) (t : ℝ) :
    LocallyIntegrable (fun z : ℝ × Cell d => deriv (fun a => r a z.2) z.1)
      ((volume.restrict (Icc 0 t)).prod volume) :=
  (continuous_time_deriv h.test.smooth).locallyIntegrable

end Profile

end RoughReference

end JabinWang
