import JabinWang.ExistenceTimeIdentity
import JabinWang.ExistenceWitness
import JabinWang.ExistenceInitial

/-!
# The support inequality at the initial face
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

namespace Test

variable (u : Test N d T) (h : TimeWeight T) (P : Initial N d)

theorem temporal_integrable : Integrable (u.temporal h) (region N d T) :=
  ((u.witness h).mass.mul_of_top_left (dt_top T u.moving)).add
    ((u.witness h).entropy.mul_of_top_left (h.weight (base N d)).bounded)

theorem support (hT : 0 ≤ T) {x : Config N d} (hx : 0 ≤ P.p x) :
    P.p x * u.val (0,x) + -(h.tail 0 * (u.profile h (0,x) - 1)) ≤
      h.tail 0 * entropy (P.p x) := by
  have ha := h.tail_pos ⟨le_rfl,hT⟩
  have he := entropy_support hx (u.val (0,x) / h.tail 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he ha.le)
  change P.p x * u.val (0,x) + -(h.tail 0 * (Real.exp (u.val (0,x) / h.tail 0) - 1)) ≤ _
  rw [mul_add, mul_left_comm, mul_div_cancel₀ _ ha.ne']
  exact le_of_eq (by ring)

theorem temporal_bound (hT : 0 ≤ T) :
    (∫ x, P.p x * u.val (0,x) ∂base N d) +
      (∫ z, u.temporal h z ∂region N d T) ≤ h.tail 0 * P.S := by
  have hi : Integrable (fun x => P.p x * u.val (0,x)) (base N d) :=
    P.integrable.mul_of_top_left (spatial_top (u.moving.slice 0))
  have hj := u.temporal_integrable h
  rw [integral_prod_symm _ hj, ← integral_add hi hj.integral_prod_right,
    ← P.integral_entropy, ← integral_const_mul]
  apply integral_mono_ae (hi.add hj.integral_prod_right) (P.entropy_integrable.const_mul _)
  filter_upwards [P.nonneg] with x hx
  simp only [Pi.add_apply, u.time_integral h hT]
  exact u.support h P hT hx

end Test

end JabinWang.Existence
