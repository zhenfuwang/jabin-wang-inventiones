import JabinWang.ExistenceRemainder
import JabinWang.ExistenceCancellation
import JabinWang.ExistenceTimeIdentity

/-!
# The local entropy identity at the trial density
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (u : Test N d T) (h : TimeWeight T)

theorem spatial_identity {z : SpaceTime N d} (hz : z.1 ∈ Icc 0 T) :
    (∑ i, ∑ a, L.flux i a (dx i a u.val) (u.witness h).toState z) +
      (L.production N T).value (u.witness h).toState z * h.tail z.1 =
    L.remainder (fun x => u.profile h (z.1,x)) z.2 * h.tail z.1 := by
  rw [L.production_eq, L.remainder_eq (u.profile h) z, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul, add_mul, ← add_assoc, add_comm _ ((u.witness h).p z * _ * _), add_assoc]
  apply congrArg₂ (· + ·) rfl
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => L.flux_cancel i a u h hz

theorem local_identity {z : SpaceTime N d} (hz : z.1 ∈ Icc 0 T) :
    L.generator u.val (u.witness h).toState z +
        ((u.witness h).H z * h.a z.1 +
          (L.production N T).value (u.witness h).toState z * h.tail z.1) =
      u.temporal h z + L.remainder (fun x => u.profile h (z.1,x)) z.2 * h.tail z.1 := by
  rw [← L.spatial_identity u h hz, generator, add_add_add_comm]
  rfl

end System

end JabinWang.Existence
