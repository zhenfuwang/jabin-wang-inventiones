import JabinWang.JFA.TorusReduction
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Translations of the position cell

Reduction modulo the lattice gives a measurable, volume-preserving
translation of the open cell, with an inverse almost everywhere.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped Pointwise
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (C : TorusCell V)

theorem reduce_eq {x : V} (hx : x ∈ C.region) : C.reduce x = x := by
  apply C.coord.injective
  ext i
  have h : ⌊C.coord x i⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨(hx i).1.le,(hx i).2⟩
  simp [reduce,translate,index,h]

theorem reduce_add {a : V} (ha : a ∈ C.lattice) (x : V) :
    C.reduce (x + a) = C.reduce x := by
  apply C.coord.injective
  ext i
  obtain ⟨n,hn⟩ := ha i
  simp [reduce,translate,index,hn,Int.floor_add_intCast]
  ring

theorem reduce_cancel {x : V} (hx : x ∈ C.region) (a : V) :
    C.reduce (C.reduce (x + a) - a) = x := by
  rw [show C.reduce (x+a) - a = x + C.translate (C.index (x+a)) by
        unfold reduce
        abel,
    C.reduce_add (C.translate_mem _), C.reduce_eq hx]

theorem countable_lattice : Countable C.lattice := by
  let f : (Fin C.dim → ℤ) → C.lattice := fun k => ⟨C.translate k,C.translate_mem k⟩
  apply Function.Surjective.countable (f := f)
  intro x
  choose k hk using x.property
  refine ⟨-k,Subtype.ext (C.coord.injective ?_)⟩
  ext i
  simp [f,translate,hk]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  (dx : Measure V) [dx.IsAddHaarMeasure]

theorem fundamental : IsAddFundamentalDomain C.lattice C.region dx := by
  refine ⟨C.region_open.measurableSet.nullMeasurableSet,?_,?_⟩
  · filter_upwards [C.reduce_mem dx] with x hx
    refine ⟨⟨C.translate (C.index x),C.translate_mem _⟩,?_⟩
    change C.translate (C.index x) + x ∈ C.region
    rw [add_comm]
    exact hx
  · intro g h hne
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,h1⟩ ⟨z,hz,h2⟩
    change (g : V) + x = y at h1
    change (h : V) + z = y at h2
    have he := congrArg C.reduce (h1.trans h2.symm)
    rw [add_comm (g : V),add_comm (h : V),C.reduce_add g.property,C.reduce_add h.property,
      C.reduce_eq hx,C.reduce_eq hz] at he
    subst z
    exact hne (Subtype.ext (add_right_cancel (h1.trans h2.symm)))

theorem preserve_reduce_add (a : V) :
    MeasurePreserving (fun x => C.reduce (x + a)) (dx.restrict C.region) (dx.restrict C.region) := by
  letI := C.countable_lattice
  have h := C.fundamental dx
  have he : MeasurableEmbedding (a + ·) :=
    (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
  have ht := (measurePreserving_add_left dx a).restrict_image_emb he C.region
  have hm : Measurable (fun x => C.reduce (a + x)) :=
    C.reduce_measurable.comp (measurable_const.add measurable_id)
  simp_rw [add_comm _ a]
  refine ⟨hm,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm]
  calc
    _ = ∫⁻ x in a +ᵥ C.region, f (C.reduce x) ∂dx :=
      ht.lintegral_comp (hf.comp C.reduce_measurable)
    _ = ∫⁻ x in C.region, f (C.reduce x) ∂dx := by
      apply (h.vadd_of_comm a).setLIntegral_eq h
      intro g x
      change f (C.reduce ((g : V) + x)) = _
      rw [add_comm,C.reduce_add g.property]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem C.region_open.measurableSet] with x hx
      rw [C.reduce_eq hx]

end
end JabinWang.JFA.TorusCell
