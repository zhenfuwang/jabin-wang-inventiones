import JabinWang.ExistenceMatrix

/-!
# Cancelling the entire empirical matrix row
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)

noncomputable def rowHessian (φ : Config N d → ℝ) (i : Fin N) (x : Config N d) :=
  (∑ l : Fin N, L.matrixPair φ i l x) / N

theorem rowHessian_eq (φ : Config N d → ℝ) (i : Fin N) (z : SpaceTime N d) :
    L.rowHessian φ i z.2 = ∑ a, ∑ j, jointPartial i j (jointPartial i a φ) z.2 *
      particleRow (L.W a j) i z := by
  simp only [rowHessian, matrixPair, particleRow, empiricalRowMean, ← mul_div_assoc,
    Finset.mul_sum, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem row_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    Integrable (L.rowHessian φ i) (base N d) :=
  (integrable_finset_sum _ fun l _ => L.pair_integrable h i l).div_const _

theorem row_zero {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    (∫ x, L.rowHessian φ i x ∂base N d) = 0 := by
  unfold rowHessian
  rw [integral_div, integral_finset_sum _ fun l _ => L.pair_integrable h i l]
  simp [L.matrix_pair_zero h]

end System

end JabinWang.Existence
