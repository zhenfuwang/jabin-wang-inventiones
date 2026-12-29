import JabinWang.JFA.FinitePeriods

/-!
# An exact integral formula for finite periodization

The open tiles are disjoint, and their union covers the relevant
support except for a null set of lattice hyperplanes.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : TorusCell V} {R τ T M : ℝ} {A : Finset V} {ψ : Point V → ℝ}
    {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}

variable (u : Periods C R A)
include u

theorem Periods.disjoint : (A : Set V).Pairwise (Function.onFun Disjoint C.tile) := by
  intro a ha b hb hn
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hx : z.1 + a ∈ C.region := hz.1
  have hy : z.1 + b ∈ C.region := hw.1
  have he : (z.1 + b) - (z.1 + a) ∈ C.lattice := by
    rw [add_sub_add_left_eq_sub]
    exact C.lattice.sub_mem (u.lattice _ hb) (u.lattice _ ha)
  exact hn (add_left_cancel (C.unique hx (C.region_closed hy) he))

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

theorem Periods.covering (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] :
    ∀ᵐ z ∂dx.prod dv, ‖z.1‖ ≤ R → z ∈ ⋃ a ∈ A, C.tile a := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (C.reduce_mem dx)] with z hz
  intro hb
  let a := C.translate (C.index z.1)
  have hn : ‖a‖ ≤ C.size + R := by
    have he := norm_sub_le (z.1+a) z.1
    rw [add_sub_cancel_left] at he
    exact he.trans (add_le_add (C.bounded (C.region_closed hz)).le hb)
  exact mem_iUnion₂.mpr ⟨a,u.covers a (C.translate_mem _) hn,hz,mem_univ _⟩

theorem Periods.integral {F : Phase V → ℝ} (hi : Integrable F (dx.prod dv))
    (hf : ∀ z, F z ≠ 0 → ‖z.1‖ ≤ R) :
    (∫ z, ∑ a ∈ A, F (z+(-a,0)) ∂C.phase dx dv) = ∫ z, F z ∂dx.prod dv := by
  have hm (a) : MeasurableSet (C.tile a) :=
    C.strip_open.measurableSet.preimage (measurable_id.add_const _)
  have hj a : Integrable (fun z => F (z+(-a,0))) (C.phase dx dv) := by
    rw [C.phase_eq]
    exact ((measurePreserving_add_right (dx.prod dv) (-a,0)).integrable_comp_of_integrable
      hi).integrableOn
  have he a : (∫ z, F (z+(-a,0)) ∂C.phase dx dv) = ∫ z in C.tile a, F z ∂dx.prod dv := by
    rw [← (C.tile_preserving dx dv a).integral_comp
      (Homeomorph.addRight (a,(0:V))).measurableEmbedding]
    simp [add_assoc,show ((0:V),(0:V)) = (0 : Phase V) from rfl]
  rw [integral_finset_sum _ fun a _ => hj a]
  simp_rw [he]
  rw [← integral_biUnion_finset A (fun a _ => hm a) u.disjoint (fun _ _ => hi.integrableOn)]
  have hs : MeasurableSet (⋃ a ∈ A, C.tile a) :=
    Finset.measurableSet_biUnion A fun a _ => hm a
  rw [← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [u.covering dx dv] with z hz
  by_cases h : F z = 0
  · simp [indicator,h]
  exact indicator_of_mem (hz (hf z h)) _


end
end JabinWang.JFA.TorusCell
