import JabinWang.ExistenceSystem
import JabinWang.ExistenceLaw
import JabinWang.JointFisher

/-!
# The weak gradient vector and its squared norm
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (v : Population N d T)

noncomputable def vector (i : Fin N) (z : SpaceTime N d) :=
  ∑ j, v.w (i,j) z • L.e j

theorem coordinate (i : Fin N) (j : Fin d) (z : SpaceTime N d) :
    ⟪L.vector v i z, L.e j⟫ = v.w (i,j) z := by
  simp [vector, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp L.orthonormal]

theorem squared (i : Fin N) (z : SpaceTime N d) :
    ‖L.vector v i z‖ ^ 2 = ∑ j, v.w (i,j) z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs =>
    rhs
    unfold vector
  simp only [inner_sum, real_inner_smul_right, L.coordinate, sq]

theorem vector_measurable (i : Fin N) : StronglyMeasurable (L.vector v i) := by
    have h (j : Fin d) (_ : j ∈ Finset.univ) :
        StronglyMeasurable (fun z => v.w (i,j) z • L.e j) :=
      (v.field (i,j)).stronglyMeasurable.smul stronglyMeasurable_const
    have hk := Finset.stronglyMeasurable_sum Finset.univ h
    rw [show L.vector v i = ∑ j, (fun z => v.w (i,j) z • L.e j) from by
      funext z
      simp [vector, Finset.sum_apply]]
    exact hk

theorem vector_vacuum (hv : v.FiniteCost) (hs : s ≤ T) (i : Fin N) :
    ∀ᵐ z ∂region N d s, v.p z = 0 → L.vector v i z = 0 := by
  have hh : ∀ᵐ z ∂region N d T, ∀ j : Fin d, v.p z = 0 → v.w (i,j) z = 0 :=
    ae_all_iff.mpr fun j => hv.vacuum (i,j)
  filter_upwards [ae_mono (region_le N d hs) hh] with z hz hp
  exact Finset.sum_eq_zero fun j _ => by rw [hz j hp, zero_smul]

theorem squared_over_density (i : Fin N) (z : SpaceTime N d) :
    ‖L.vector v i z‖ ^ 2 / v.p z = ∑ j, v.I (i,j) z := by
  rw [L.squared, Finset.sum_div]
  rfl

end System

end JabinWang.Existence
