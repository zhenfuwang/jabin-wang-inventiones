import JabinWang.JFA.FaceContinuity
import JabinWang.JFA.FluxEquation

/-!
# A flat torus in the position coordinates of kinetic phase space

The lattice consists of the points with integer coordinates in a
chosen linear chart. We integrate on the open unit parallelotope.
The identified faces are specified using its closed counterpart.
The velocity coordinates are never identified.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

structure TorusCell (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  dim : ℕ
  coord : V ≃L[ℝ] (Fin dim → ℝ)

namespace TorusCell

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : TorusCell V)

def standard {d : ℕ} (e : Module.Basis (Fin d) ℝ V) [FiniteDimensional ℝ V] :
    TorusCell V := ⟨d,e.equivFun.toContinuousLinearEquiv⟩

def lattice : AddSubgroup V where
  carrier := {x | ∀ j, ∃ n : ℤ, C.coord x j = n}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy j
    obtain ⟨a,ha⟩ := hx j
    obtain ⟨b,hb⟩ := hy j
    exact ⟨a+b,by simp [ha,hb]⟩
  neg_mem' := by
    intro x hx j
    obtain ⟨a,ha⟩ := hx j
    exact ⟨-a,by simp [ha]⟩

def region : Set V := {x | ∀ j, C.coord x j ∈ Ioo (0:ℝ) 1}

def closed : Set V := {x | ∀ j, C.coord x j ∈ Icc (0:ℝ) 1}

theorem region_open : IsOpen C.region := by
  unfold region
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage
    ((continuous_apply j).comp C.coord.continuous)

theorem region_nonempty : C.region.Nonempty := by
  refine ⟨C.coord.symm (fun _ => 1/2),fun j => ?_⟩
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  norm_num

theorem region_closed : C.region ⊆ C.closed := fun _ hx j => Ioo_subset_Icc_self (hx j)

def size : ℝ := ‖C.coord.symm.toContinuousLinearMap‖ + 1

theorem size_pos : 0 < C.size := by unfold size; positivity

theorem bounded {x : V} (hx : x ∈ C.closed) : ‖x‖ < C.size := by
  have h : ‖C.coord x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hx i).1]
    exact (hx i).2
  have hu := (C.coord.symm.toContinuousLinearMap.le_opNorm (C.coord x)).trans
    (mul_le_of_le_one_right (norm_nonneg _) h)
  change ‖C.coord.symm (C.coord x)‖ ≤ _ at hu
  rw [C.coord.symm_apply_apply] at hu
  exact hu.trans_lt (lt_add_one _)

theorem unique {x y : V} (hx : x ∈ C.region) (hy : y ∈ C.closed)
    (h : y - x ∈ C.lattice) : x = y := by
  apply C.coord.injective
  funext j
  obtain ⟨k,hk⟩ := h j
  rw [map_sub, Pi.sub_apply] at hk
  have h1 : (-1:ℤ) < k := by
    exact_mod_cast (show (-1:ℝ) < (k:ℝ) by linarith [(hx j).2,(hy j).1])
  have h2 : k < (1:ℤ) := by
    exact_mod_cast (show (k:ℝ) < 1 by linarith [(hx j).1,(hy j).2])
  have hk0 : k = 0 := by omega
  rw [hk0,Int.cast_zero] at hk
  exact (sub_eq_zero.mp hk).symm

/-- Opposite faces at the same velocity. -/
def identified (z w : Phase V) :=
  z.1 ∈ C.closed ∧ w.1 ∈ C.closed ∧ w.1 - z.1 ∈ C.lattice ∧ z.2 = w.2

def strip : Set (Phase V) := C.region ×ˢ univ

theorem strip_open : IsOpen C.strip := C.region_open.prod isOpen_univ

theorem identified_distinct {z w : Phase V} (h : C.identified z w) (hne : z ≠ w) :
    z ∉ C.strip ∧ w ∉ C.strip := by
  refine ⟨fun hz => hne (Prod.ext (C.unique hz.1 h.2.1 h.2.2.1) h.2.2.2),fun hw => ?_⟩
  have hm : z.1 - w.1 ∈ C.lattice := by
    simpa using C.lattice.neg_mem h.2.2.1
  exact hne (Prod.ext (C.unique hw.1 h.1 hm).symm h.2.2.2)

def position (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Phase V →L[ℝ] Phase V := (ContinuousLinearMap.fst ℝ V V).prod 0

theorem position_bound {z : Phase V} (hz : z.1 ∈ C.closed) :
    ‖position V z‖ < C.size := by
  change ‖(z.1,(0:V))‖ < _
  rw [Prod.norm_def,norm_zero]
  exact max_lt (C.bounded hz) C.size_pos

theorem position_sub {z w : Phase V} (h : C.identified z w) : position V (w-z) = w-z := by
  exact Prod.ext rfl (sub_eq_zero.mpr h.2.2.2.symm).symm

def faces : Boundary (Phase V) where
  rel := C.identified
  pos := position V
  radius := C.size
  positive := C.size_pos
  faces _ _ h := ⟨C.position_bound h.1,C.position_bound h.2.1,C.position_sub h⟩

def jointFaces (n : ℕ) : Boundary (Fin n → Phase V) where
  rel z w := ∀ i, C.identified (z i) (w i)
  pos := ContinuousLinearMap.pi fun i => (position V).comp (ContinuousLinearMap.proj i)
  radius := C.size
  positive := C.size_pos
  faces x y h := by
    refine ⟨(pi_norm_lt_iff C.size_pos).mpr fun i => C.position_bound (h i).1,
      (pi_norm_lt_iff C.size_pos).mpr fun i => C.position_bound (h i).2.1,?_⟩
    exact funext fun i => C.position_sub (h i)

end TorusCell
end
end JabinWang.JFA
