import JabinWang.JFA.Proposition2
import JabinWang.JFA.LiftFromCell

/-!
# A periodic bounded representative and its mean field

Clipping an essentially bounded force can lose pointwise periodicity.
Restrict the measurable version to one cell and extend it by reduction
before applying the nonlinear splitting scheme.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

variable {k : V → V}

theorem Kernel.version [NoAtoms dx] (hk : C.Kernel dx k) :
    ∃ l : V → V, l =ᵐ[dx] k ∧ (∀ a ∈ C.lattice, Function.Periodic l a) ∧
      BoundedForce (convolutionForce l) (eLpNorm k ∞ dx).toReal := by
  obtain ⟨l,hl,_,hb⟩ := bounded_version hk.lift
  have hm : Measurable l := by
    simpa [Function.comp_def, Function.uncurry] using
      hb.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : V))))
  refine ⟨l ∘ C.reduce,?_,?_,(hm.comp C.reduce_measurable).comp
    (measurable_fst.sub measurable_snd),hb.nonneg,?_⟩
  · filter_upwards [C.reduce_ae (ae_restrict_of_ae hl)] with x hx
    exact hx.trans (hk.invariant x)
  · intro a ha x
    simp only [Function.comp_apply,C.reduce_add ha]
  · intro x y
    simpa [convolutionForce] using hb.bound (C.reduce (x-y)) 0

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem mean_periodic (hl : ∀ a ∈ C.lattice, Function.Periodic k a)
    (q : ℝ → Phase V → ℝ) :
    C.Periodic (Function.uncurry (meanDrift (C.phase dx dv) Prod.fst (convolutionForce k) q)) := by
  intro a ha w
  rcases w with ⟨t,x,v⟩
  simp only [Function.uncurry_apply_pair,Prod.mk_add_mk,add_zero,meanDrift,field]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [convolutionForce,add_sub_right_comm x,hl a ha _]


end
end JabinWang.JFA.TorusCell
