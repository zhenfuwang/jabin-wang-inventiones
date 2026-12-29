import JabinWang.JFA.TorusVolume

/-!
# Almost everywhere tiling by translates of a kinetic cell

On a bounded set of positions, finitely many translated cells suffice.
Velocity is unrestricted. All omitted faces have Haar measure zero.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : TorusCell V)
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

/-- The hyperplanes at integer positions are negligible, also for
a non-orthogonal coordinate system. -/
theorem off_faces : ∀ᵐ x ∂dx, ∀ j, ∀ n : ℤ, C.coord x j ≠ n := by
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro n
  let L : V →ₗ[ℝ] ℝ := (LinearMap.proj j).comp C.coord.toLinearMap
  have hz : (LinearMap.ker L) ≠ ⊤ := by
    intro he
    have h : C.coord.symm (fun _ => 1) ∈ LinearMap.ker L := he.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h
    change C.coord (C.coord.symm (fun _ => 1)) j = 0 at h
    simp at h
  have hm := Measure.addHaar_submodule dx _ hz
  have ht := measure_preimage_add_right dx (C.coord.symm (fun _ => -(n:ℝ))) (LinearMap.ker L : Set V)
  refine ae_iff.mpr (measure_mono_null ?_ (ht.trans hm))
  intro x hx
  change ¬ C.coord x j ≠ n at hx
  change L (x + _) = 0
  change C.coord (x + _) j = 0
  rw [map_add,Pi.add_apply,not_not.mp hx,C.coord.apply_symm_apply,add_neg_cancel]

def tile (a : V) : Set (Phase V) := (fun z => z + (a,0)) ⁻¹' C.strip

omit [dv.IsAddHaarMeasure] in
/-- A compact set of positions admits a finite cover modulo null sets. -/
theorem tiling {s : Set V} (hs : IsCompact s) :
    ∃ A : Finset V, (∀ a ∈ A, a ∈ C.lattice) ∧
      (s ×ˢ (univ : Set V)) ≤ᶠ[ae (dx.prod dv)] ⋃ a ∈ A, C.tile a := by
  classical
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn C.coord.continuous.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (B+1)
  let S := (univ : Set (Fin C.dim)).pi fun _ => Icc (-(N:ℤ)) (N:ℤ)
  have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  let shift := fun k : Fin C.dim → ℤ => C.coord.symm fun i => -(k i : ℝ)
  refine ⟨hS.toFinset.image shift,?_,?_⟩
  · intro a ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    exact fun j => ⟨-(k j),by simp [shift]⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (C.off_faces dx)] with z hz
    intro h
    let k := fun i => ⌊C.coord z.1 i⌋
    have hk (j) : (k j : ℝ) < C.coord z.1 j :=
      (Int.floor_le _).lt_of_ne (hz j (k j)).symm
    have hu (j) : C.coord z.1 j < (k j : ℝ) + 1 := Int.lt_floor_add_one _
    have hmem : k ∈ S := by
      intro j _
      have he := abs_le.mp ((norm_le_pi_norm (C.coord z.1) j).trans (hB _ h.1))
      constructor
      · exact_mod_cast (show -(N:ℝ) ≤ (k j : ℝ) by linarith [hu j])
      · exact_mod_cast (show (k j : ℝ) ≤ N by linarith [hk j])
    refine mem_iUnion₂.mpr ⟨shift k,Finset.mem_image.mpr ⟨k,hS.mem_toFinset.mpr hmem,rfl⟩,
      fun j => ?_,mem_univ _⟩
    change C.coord (z.1 + shift k) j ∈ Ioo (0:ℝ) 1
    simp only [shift,map_add,Pi.add_apply,ContinuousLinearEquiv.apply_symm_apply]
    constructor <;> linarith [hk j,hu j]

theorem tile_preserving (a : V) :
    MeasurePreserving (fun z => z + (a,0)) ((dx.prod dv).restrict (C.tile a)) (C.phase dx dv) := by
  rw [C.phase_eq]
  exact (measurePreserving_add_right (dx.prod dv) _).restrict_preimage C.strip_open.measurableSet

/-- The same multiplier works for every periodic integrand on a given
strip. This is useful for uniform bounds on a family of solutions. -/
theorem strip_bound {s : Set V} (hs : IsCompact s) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ f : Phase V → ℝ, (∀ a ∈ C.lattice, Function.Periodic f (a,0)) →
      Integrable f (C.phase dx dv) →
      IntegrableOn f (s ×ˢ univ) (dx.prod dv) ∧
      (∫ z in s ×ˢ univ, ‖f z‖ ∂dx.prod dv) ≤ k * ∫ z, ‖f z‖ ∂C.phase dx dv := by
  classical
  obtain ⟨A,hA,ha⟩ := C.tiling dx dv hs
  let μ := fun a : A => (dx.prod dv).restrict (C.tile a)
  have hm : (dx.prod dv).restrict (s ×ˢ univ) ≤ ∑ a, μ a := by
    rw [← Measure.sum_fintype]
    exact (Measure.restrict_mono_ae ha).trans (Measure.restrict_biUnion_le (s := C.tile)
      (T := (A : Set V)) A.countable_toSet)
  refine ⟨(Fintype.card A : ℝ),by positivity,fun f hf hi => ?_⟩
  have he (a : A) : f ∘ (fun z => z + (a.val,0)) = f := funext (hf a (hA _ a.property))
  have ht (a : A) : Integrable f (μ a) := by
    have h := (C.tile_preserving dx dv a).integrable_comp_of_integrable hi
    rwa [he a] at h
  have hu : Integrable f (∑ a, μ a) :=
    integrable_finset_sum_measure.mpr (fun a _ => ht a)
  refine ⟨hu.mono_measure hm,(integral_mono_measure hm (ae_of_all _ fun _ => norm_nonneg _)
    hu.norm).trans_eq ?_⟩
  rw [integral_finset_sum_measure (fun a _ => (ht a).norm)]
  have hEq (a : A) : (∫ z, ‖f z‖ ∂μ a) = ∫ z, ‖f z‖ ∂C.phase dx dv := by
    have hi' := (C.tile_preserving dx dv a).integral_comp
      (Homeomorph.addRight (a.val,(0:V))).measurableEmbedding (fun z => ‖f z‖)
    simpa only [hf a (hA _ a.property) _,μ] using hi'
  simp only [hEq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem local_integrability {f : Phase V → ℝ} (hf : ∀ a ∈ C.lattice, Function.Periodic f (a,0))
    (hi : Integrable f (C.phase dx dv)) : LocallyIntegrable f (dx.prod dv) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨_,_,hb⟩ := C.strip_bound dx dv (hK.image continuous_fst)
  exact (hb f hf hi).1.mono_set fun z hz => ⟨⟨z,hz,rfl⟩,mem_univ _⟩

end
end JabinWang.JFA.TorusCell
