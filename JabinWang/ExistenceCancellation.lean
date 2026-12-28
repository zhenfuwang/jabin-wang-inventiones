import JabinWang.ExistenceFlux
import JabinWang.ExistenceWitness

/-!
# Cancellation of diffusion and the bounded vector potential
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalar_cancel {p w r A : ℝ} (hp : 0 < p) (he : w * A = p * r) (F U σ : ℝ) :
    (p * F + p * U - w * σ) * r + (-(w * U) + σ * action p w) * A = w * F * A := by
  have hi : action p w * A = w * r := by
    rw [action, div_mul_eq_mul_div, div_eq_iff hp.ne', sq, mul_assoc, he]
    ring
  rw [add_mul (-(w * U)), mul_assoc σ, hi]
  linear_combination -(F + U) * he

namespace System
variable (L : System d E)

noncomputable def work (i : Fin N) (a : Fin d) (v : Population N d T) (z : SpaceTime N d) :=
  -(v.w (i,a) z * particleRow (L.U a) i z) + L.σ * v.I (i,a) z

theorem production_eq (v : Population N d T) (z : SpaceTime N d) :
    (L.production N T).value v z =
      ∑ i, (v.p z * L.f (z.2 i) + ∑ a, L.work i a v z) := by
  simp only [production, Production.value, liftSum, work, Fintype.sum_prod_type,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, sub_eq_add_neg, add_assoc]

theorem flux_cancel (i : Fin N) (a : Fin d) (u : Test N d T) (h : TimeWeight T)
    {z : SpaceTime N d} (hz : z.1 ∈ Icc 0 T) :
    L.flux i a (dx i a u.val) (u.witness h).toState z +
      L.work i a (u.witness h).toState z * h.tail z.1 =
    (siteForm (L.multiplier a) i
      (jointPartial i a (fun x => u.profile h (z.1,x))) z.2 -
      ∑ j, dx i j (dx i a (u.profile h)) z * particleRow (L.W a j) i z) * h.tail z.1 := by
  have he (j : Fin d) :
      pairing i j (dx i a u.val) (u.witness h).toState z =
        dx i j (dx i a (u.profile h)) z * h.tail z.1 :=
    (u.scaled_hessian h i a j hz).symm
  have hs : siteFlux (L.multiplier a) i (dx i a u.val) (u.witness h).toState z =
      siteForm (L.multiplier a) i (jointPartial i a (fun x => u.profile h (z.1,x))) z.2 *
        h.tail z.1 := by
    unfold siteFlux siteForm
    have hd : (u.witness h).p z * dx i a u.val z =
        dx i a (u.profile h) z * h.tail z.1 := (u.scaled_dx h i a hz).symm
    rw [sub_mul,Finset.sum_mul,hd,mul_right_comm]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [he,mul_right_comm]
    rfl
  have hc := scalar_cancel (u.profile_pos h z) (u.scaled_dx h i a hz)
      0 (particleRow (L.U a) i z) L.σ
  simp only [mul_zero,zero_add,zero_mul] at hc
  unfold flux work
  rw [hs,sub_mul _ _ (h.tail z.1),Finset.sum_mul]
  have hx : (∑ j, pairing i j (dx i a u.val) (u.witness h).toState z *
        particleRow (L.W a j) i z) =
      ∑ j, dx i j (dx i a (u.profile h)) z * particleRow (L.W a j) i z * h.tail z.1 := by
    exact Finset.sum_congr rfl fun j _ => by rw [he,mul_right_comm]
  rw [hx]
  simp only [State.I,Test.witness]
  linarith only [hc]

end System

end JabinWang.Existence
