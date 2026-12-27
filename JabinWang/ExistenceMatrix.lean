import JabinWang.ExistenceSystem
import JabinWang.ExistenceGradient
import JabinWang.PeriodicParts

/-!
# Vanishing of the translated double divergence
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)

theorem matrix_composed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a j : Fin d) {Y : Ω → Cell d} (hY : Measurable Y) :
    MemLp (fun x => L.W a j (Y x)) ∞ μ :=
  memLp_top_of_bound ((L.split.matrix_meas a j).comp hY).aestronglyMeasurable L.B
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (L.split.matrix_bound _ _ _))

theorem translated_double {φ : Cell d → ℝ} (h : PeriodicTest φ) (b : Cell d) :
    (∫ y, ∑ a, ∑ j, cellPartial j (cellPartial a φ) y * L.W a j (y - b) ∂torusVolume d) = 0 := by
  have hp (a j : Fin d) :
      Integrable (fun y => cellPartial j (cellPartial a φ) y * L.W a j (y - b))
        (torusVolume d) :=
    ((h.partial a).partial j).integrable.mul_of_top_left
      (L.matrix_composed a j (measurable_id.sub measurable_const))
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ fun j _ => hp a j)]
  refine Eq.trans ?_ (L.split.double _ (h.shift b))
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun j _ => hp a j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [cellPartial_shift, cellPartial_shift]
  let f y := cellPartial j (cellPartial a φ) y * L.W a j (y - b)
  have hf : ∀ n : Fin d → ℤ, Function.Periodic f (fun k => (n k : ℝ)) := by
    intro n y
    unfold f
    rw [((h.partial a).partial j).2 n, add_sub_right_comm, L.split.matrix_per a j n]
  refine (integral_cell_shift hf b).symm.trans ?_
  simp only [f, add_sub_cancel_right, mul_comm]

noncomputable def matrixPair (φ : Config N d → ℝ) (i l : Fin N) (x : Config N d) :=
  ∑ a, ∑ j, jointPartial i j (jointPartial i a φ) x * L.W a j (x i - x l)

theorem pair_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i l : Fin N) :
    Integrable (L.matrixPair φ i l) (base N d) :=
  integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun j _ =>
    (spatial_integrable (partial_joint (partial_joint h i a) i j)).mul_of_top_left
      (L.matrix_composed a j ((measurable_pi_apply i).sub (measurable_pi_apply l)))

theorem matrix_pair_zero {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i l : Fin N) :
    (∫ x, L.matrixPair φ i l x ∂base N d) = 0 := by
  by_cases hl : l = i
  · simp [matrixPair, hl, L.split.matrix_zero]
  refine Eq.trans (integral_eq_of_update (torusVolume d) i (L.pair_integrable h i l)
    (g := fun _ => 0) (integrable_const _) ?_) (by simp)
  intro x
  rw [integral_zero]
  have hh := L.translated_double (joint_update h x i) (x l)
  have he (a : Fin d) : cellPartial a (fun y => φ (Function.update x i y)) =
      (fun y => jointPartial i a φ (Function.update x i y)) :=
    funext (joint_update_partial h x i a)
  simp only [he, joint_update_partial (partial_joint h i _)] at hh
  simpa only [matrixPair, Function.update_self, Function.update_of_ne hl] using hh

end System

end JabinWang.Existence
