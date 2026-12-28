import JabinWang.ExistenceExternal
import JabinWang.ExistenceMatrixRow

/-!
# The residual spatial divergence integrates to zero
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)

noncomputable def remainder (φ : Config N d → ℝ) (x : Config N d) :=
  ∑ i, (L.external φ i x - L.rowHessian φ i x)

theorem remainder_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) :
    Integrable (L.remainder φ) (base N d) :=
  integrable_finset_sum _ fun i _ => (L.external_integrable h i).sub (L.row_integrable h i)

theorem remainder_zero {φ : Config N d → ℝ} (h : JointPeriodicTest φ) :
    (∫ x, L.remainder φ x ∂base N d) = 0 := by
  unfold remainder
  erw [integral_finset_sum _ fun i _ => (L.external_integrable h i).sub (L.row_integrable h i)]
  exact Finset.sum_eq_zero fun i _ => by
    erw [integral_sub (L.external_integrable h i) (L.row_integrable h i),
      L.external_zero h, L.row_zero h, sub_zero]

theorem remainder_eq (p : SpaceTime N d → ℝ) (z : SpaceTime N d) :
    L.remainder (fun x => p (z.1,x)) z.2 =
      ∑ i, (p z * L.f (z.2 i) + ∑ a, (siteForm (L.multiplier a) i
          (jointPartial i a (fun x => p (z.1,x))) z.2 -
        ∑ j, dx i j (dx i a p) z * particleRow (L.W a j) i z)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold external advection
  rw [L.rowHessian_eq _ i z, Finset.sum_sub_distrib]
  unfold dx
  rw [add_comm _ (p (z.1,z.2) * L.f (z.2 i)), add_sub_assoc]

end System

end JabinWang.Existence
