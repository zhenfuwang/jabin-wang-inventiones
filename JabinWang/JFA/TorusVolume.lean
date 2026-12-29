import JabinWang.JFA.TorusCell

/-!
# Volume, interior and periodicity on the kinetic cell
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : TorusCell V)

def Periodic {F : Type*} (f : Point V → F) :=
  ∀ a ∈ C.lattice, Function.Periodic f (0,a,0)

theorem Periodic.one {C : TorusCell V} {F : Type*} {f : Point V → F} (hf : C.Periodic f)
    (i : Unit) : C.faces.Glued (f ∘ (single V).view i) := by
  intro x y h t
  have hv : y.2 - x.2 = 0 := sub_eq_zero.mpr h.2.2.2.symm
  exact Eventually.of_forall fun w => by
    change f (w + (0,y.1-x.1,y.2-x.2)) = f w
    rw [hv]
    exact hf _ h.2.2.1 w

theorem Periodic.many {C : TorusCell V} {F : Type*} {f : Point V → F} (hf : C.Periodic f)
    {n : ℕ} (i : Fin n) : (C.jointFaces n).Glued (f ∘ (particles n V).view i) := by
  intro x y h t
  have hv : (y i).2 - (x i).2 = 0 := sub_eq_zero.mpr (h i).2.2.2.symm
  exact Eventually.of_forall fun w => by
    change f ((w.1,w.2 i) + (0,(y i).1-(x i).1,(y i).2-(x i).2)) = f (w.1,w.2 i)
    rw [hv]
    exact hf _ (h i).2.2.1 _

variable [MeasurableSpace V]

/-- Lebesgue volume in a fundamental cell times the velocity volume. -/
abbrev phase (dx dv : Measure V) := (dx.restrict C.region).prod dv

variable [BorelSpace V] [FiniteDimensional ℝ V] (dx dv : Measure V) [SigmaFinite dx] [SigmaFinite dv]

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem phase_eq : C.phase dx dv = (dx.prod dv).restrict C.strip :=
  Measure.restrict_prod_eq_prod_univ _

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem phase_ac : C.phase dx dv ≪ dx.prod dv := by
  rw [C.phase_eq]
  exact Measure.absolutelyContinuous_restrict

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem joint_eq (n : ℕ) : iid (C.phase dx dv) n =
    (iid (dx.prod dv) n).restrict (univ.pi fun _ => C.strip) := by
  rw [C.phase_eq]
  exact (Measure.restrict_pi_pi _ _).symm

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem joint_ac (n : ℕ) : iid (C.phase dx dv) n ≪ iid (dx.prod dv) n := by
  rw [C.joint_eq]
  exact Measure.absolutelyContinuous_restrict

theorem inside : C.faces.Interior (C.phase dx dv) := by
  refine ⟨C.strip,C.strip_open,?_,fun _ _ h => C.identified_distinct h⟩
  rw [C.phase_eq]
  exact ae_restrict_mem C.strip_open.measurableSet

theorem joint_inside (n : ℕ) : (C.jointFaces n).Interior (iid (C.phase dx dv) n) := by
  let O := (univ : Set (Fin n)).pi fun _ => C.strip
  have ho : IsOpen O := by
    have he : O = ⋂ i : Fin n, (fun z : Fin n → Phase V => z i) ⁻¹' C.strip := by
      ext z
      simp [O,Set.mem_pi]
    rw [he]
    exact isOpen_iInter_of_finite fun i => C.strip_open.preimage (continuous_apply i)
  refine ⟨O,ho,?_,?_⟩
  · rw [C.joint_eq]
    exact ae_restrict_mem ho.measurableSet
  · intro x y h hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨hx,hy⟩ := C.identified_distinct (h i) hi
    exact ⟨fun hu => hx (hu i (mem_univ _)),fun hu => hy (hu i (mem_univ _))⟩

omit [SigmaFinite dx] in
theorem region_finite [IsLocallyFiniteMeasure dx] :
    dx C.region < ∞ := by
  exact (measure_mono (show C.region ⊆ Metric.closedBall (0:V) C.size from
    fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]
                   exact (C.bounded (C.region_closed hx)).le)).trans_lt
    ((isCompact_closedBall _ _).measure_lt_top)

end
end JabinWang.JFA.TorusCell
