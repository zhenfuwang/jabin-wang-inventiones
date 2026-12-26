import JabinWang.SobolevFields
import JabinWang.SobolevDensity
import JabinWang.SobolevIntegrability
import JabinWang.SlicedEquation

/-!
# A continuous representative from Sobolev slices and a weak time equation

The spatial estimate is uniform at almost every time. Testing the time
equation determines the missing traces, including the terminal value.
Only local integrability of the time derivative enters the construction.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {E : Type*} {r r' r'' : ℝ → Cell d → ℝ}
  {P Q Q' : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {T M c : ℝ}

/-- The chosen reference, its initial and almost-everywhere identifications,
the normalized density at every time and quantitative spatial regularity. -/
structure SobolevReference (r r' : ℝ → Cell d → ℝ)
    (P Q : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (T c M : ℝ) : Prop where
  fields : SobolevFields P Q T M
  slab : ReferenceSlab r' Q R T
  equation : ReferenceTimeEquation r' R.dt T
  initial : r' 0 =ᵐ[volume] r 0
  agree : ∀ᵐ s ∂volume.restrict (Icc 0 T), r' s =ᵐ[volume] r s
  lipschitz : ∀ s ∈ Icc 0 T, ∀ x y,
    dist (r' s x) (r' s y) ≤ d * sobolevGradientBound d M * dist x y
  density : ∀ s ∈ Icc 0 T, (∀ x, c ≤ r' s x) ∧ (∫ x, r' s x ∂torusVolume d) = 1

/-- The density is unique pointwise on the whole closed slab. -/
theorem SobolevReference.unique (h : SobolevReference r r' P Q R T c M)
    (h' : SobolevReference r r'' P Q' R T c M) (ht : 0 < T) :
    EqOn r' r'' (Icc 0 T) := by
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 T), r' s = r'' s := by
    filter_upwards [h.agree, h'.agree, ae_restrict_mem measurableSet_Icc] with s hs hs' hsT
    have hc : Continuous (r' s) := h.slab.continuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hsT, trivial⟩)
    have hc' : Continuous (r'' s) := h'.slab.continuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hsT, trivial⟩)
    exact (Continuous.ae_eq_iff_eq volume hc hc').mp (hs.trans hs'.symm)
  intro s hs
  funext x
  have hc : ContinuousOn (fun u => r' u x) (Icc 0 T) := h.slab.continuous.comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, trivial⟩)
  have hc' : ContinuousOn (fun u => r'' u x) (Icc 0 T) := h'.slab.continuous.comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, trivial⟩)
  exact Measure.eqOn_Icc_of_ae_eq volume ht.ne
    (he.mono fun _ hu => congrFun hu x) hc hc' hs

theorem SobolevSlab.withFields (h : SobolevSlab r P T c M) (ht : 0 < T)
    (hM : 0 ≤ M) (hq : SobolevFields P Q T M)
    (htime : ReferenceTimeEquation r R.dt T) (hm : Measurable (Function.uncurry R.dt))
    (h₀ : LocallyIntegrable (r 0) volume)
    (hg : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 T)).prod volume)) :
    ∃ r', SobolevReference r r' P Q R T c M := by
  have hi := locallyIntegrable_of_slices h.measurable hM
    (h.spatial.mono fun _ hs => ⟨hs.density.periodic, hs.density.first⟩)
  have hL := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sobolevGradientBound_nonneg d M)
  obtain ⟨v, hv, hvm, hv₀, he, hl, hp, hd⟩ := (htime.testBalance ht hg hi).continuousDensity ht h₀ hL
    (h.spatial.mono fun _ hs => hs.lipschitz) (h.spatial.mono fun _ hs => hs.density.periodic)
    h.lower h.mass
  refine ⟨v, hq, ⟨hv, hvm, hp, hq.grad, hq.hess, hq.periodic, hm, ?_⟩,
    htime.congr ht.le hv₀ he, hv₀, he, hl, hd⟩
  filter_upwards [h.spatial, he, hq.grad_eq, hq.hess_eq] with s hs hs' hgrad hhess
  exact ⟨fun j => (hs.weak.1 j).congr hs' (hgrad j),
    fun k => (hs.weak.2 k).congr (hgrad _) (hhess k)⟩

/-- The continuous reference and the measurable derivatives require neither
linear growth of higher moments nor an estimate for the transport term. -/
theorem SobolevSlab.representative (h : SobolevSlab r P T c M) (ht : 0 < T)
    (hM : 0 ≤ M) (htime : ReferenceTimeEquation r R.dt T)
    (hm : Measurable (Function.uncurry R.dt)) (h₀ : LocallyIntegrable (r 0) volume)
    (hg : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 T)).prod volume)) :
    ∃ r' Q, SobolevReference r r' P Q R T c M := by
  obtain ⟨Q, hq, -⟩ := h.fields hM (p := fun _ => True) (ae_of_all _ fun _ => trivial)
  obtain ⟨r', hr'⟩ := h.withFields ht hM hq htime hm h₀ hg
  exact ⟨r', Q, hr'⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin d → E} {σ : ℝ}

/-- With the bounded transport input used in the entropy estimate, the
reference equation supplies the local integrability of the time derivative. -/
theorem SobolevSlab.ofEquation (h : SobolevSlab r P T c M) (ht : 0 < T)
    (hM : 0 ≤ M) (hq : SobolevFields P Q T M)
    (htime : ReferenceTimeEquation r R.dt T) (h₀ : LocallyIntegrable (r 0) volume)
    (heq : SlicedEquation r P R e σ T) :
    ∃ r', SobolevReference r r' P Q R T c M ∧ SlabEquation r' Q R e σ T := by
  have he := heq.changeReference h.measurable hq.grad hq.hess (ae_of_all _ fun _ => ae_eq_refl _)
    hq.grad_eq hq.hess_eq
  obtain ⟨B, hb⟩ := he.timeGrowth
  have hi := locallyIntegrable_of_timeGrowth heq.time hq.hess hq.periodic hM
    (ae_of_all _ hq.hessian_bound) hb
  obtain ⟨v, hv⟩ := h.withFields ht hM hq htime heq.time h₀ hi
  exact ⟨v, hv, heq.changeReference hv.slab.measurable hq.grad hq.hess hv.agree
    hq.grad_eq hq.hess_eq⟩

end JabinWang
