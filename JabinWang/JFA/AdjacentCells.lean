import JabinWang.JFA.CellTranslation

/-!
# Adjacent closed cells and the periodic lift of glued tests

All candidate lattice shifts are retained at a corner. The proof works
also for simultaneous crossings by several particles.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : TorusCell V)

theorem closed_isClosed : IsClosed C.closed := by
  unfold closed
  rw [setOf_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage
    ((continuous_apply i).comp C.coord.continuous)

theorem reduce_closed (x : V) : C.reduce x ∈ C.closed := by
  intro i
  simp only [reduce,translate,index,map_add,Pi.add_apply,ContinuousLinearEquiv.apply_symm_apply]
  constructor <;> linarith [Int.floor_le (C.coord x i), Int.lt_floor_add_one (C.coord x i)]

def adjacent := C.translate '' ((univ : Set (Fin C.dim)).pi fun _ => Icc (-1:ℤ) 1)

theorem adjacent_finite : C.adjacent.Finite :=
  (Set.Finite.pi fun _ => Set.finite_Icc _ _).image _

theorem adjacent_lattice {a : V} (ha : a ∈ C.adjacent) : a ∈ C.lattice := by
  obtain ⟨k,_,rfl⟩ := ha
  exact C.translate_mem k

theorem adjacent_near {x : V} (hx : x ∈ C.closed) :
    ∀ᶠ y in 𝓝 x, ∃ a ∈ C.adjacent, C.reduce y = y+a ∧ x+a ∈ C.closed := by
  have hu (i : Fin C.dim) : ∀ᶠ y in 𝓝 x, C.coord y i ∈ Ioo (-1:ℝ) 2 :=
    (((continuous_apply i).comp C.coord.continuous).tendsto x).eventually
      (Ioo_mem_nhds (show -1 < C.coord x i by linarith [(hx i).1])
        (show C.coord x i < 2 by linarith [(hx i).2]))
  have he (a : V) : ∀ᶠ y in 𝓝 x, y+a ∈ C.closed → x+a ∈ C.closed := by
    by_cases ha : x+a ∈ C.closed
    · exact Eventually.of_forall fun _ _ => ha
    filter_upwards [((continuous_id.add continuous_const).tendsto x).eventually
      (C.closed_isClosed.isOpen_compl.eventually_mem ha)] with y hy
    exact fun h => (hy h).elim
  filter_upwards [eventually_all.mpr hu,C.adjacent_finite.eventually_all.mpr
    (fun a _ => he a)] with y hy hh
  have ha : C.translate (C.index y) ∈ C.adjacent := by
    refine ⟨C.index y,fun i _ => ?_,rfl⟩
    have he : ⌊C.coord y i⌋ < (2:ℤ) := Int.floor_lt.mpr (by norm_num; exact (hy i).2)
    exact ⟨Int.le_floor.mpr (by norm_num; exact (hy i).1.le),by unfold index; omega⟩
  exact ⟨_,ha,rfl,hh _ ha (C.reduce_closed y)⟩

def wrap (y : Phase V) : Phase V := (C.reduce y.1,y.2)

def shifts : Set (Phase V) := (fun a => (a,0)) '' C.adjacent

theorem shifts_finite : C.shifts.Finite := C.adjacent_finite.image _

theorem wrap_near {x : Phase V} (hx : x.1 ∈ C.closed) :
    ∀ᶠ z in 𝓝 x, ∃ b ∈ C.shifts, C.wrap z = z+b ∧ C.identified x (x+b) := by
  filter_upwards [(continuous_fst.tendsto x).eventually (C.adjacent_near hx)] with z hz
  obtain ⟨a,ha,he,hc⟩ := hz
  refine ⟨(a,0),⟨a,ha,rfl⟩,Prod.ext he (add_zero _).symm,hx,hc,?_,(add_zero _).symm⟩
  change x.1+a-x.1 ∈ C.lattice
  rw [add_sub_cancel_left]
  exact C.adjacent_lattice ha

theorem joint_near {n : ℕ} {x : Fin n → Phase V} (hx : ∀ i, (x i).1 ∈ C.closed) :
    ∀ᶠ z in 𝓝 x, ∃ b ∈ (univ : Set (Fin n)).pi (fun _ => C.shifts),
      (fun i => C.wrap (z i)) = z+b ∧ (C.jointFaces n).rel x (x+b) := by
  filter_upwards [eventually_all.mpr fun i =>
    ((continuous_apply i).tendsto x).eventually (C.wrap_near (hx i))] with z hz
  choose b hb he h using hz
  exact ⟨b,fun i _ => hb i,funext he,h⟩

end
end JabinWang.JFA.TorusCell
