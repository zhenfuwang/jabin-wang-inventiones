import JabinWang.ExistenceTangent
import JabinWang.ExistenceLocalIdentity
import JabinWang.ExistenceResidual
import JabinWang.ExistencePenalty

/-!
# Feasibility for each combined test
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (P : Initial N d) (u : Test N d T) (h : TimeWeight T)

theorem integrated_identity :
    (∫ z, L.generator u.val (u.witness h).toState z ∂region N d T) +
      ((∫ z, (u.witness h).H z * h.a z.1 ∂region N d T) +
        ∫ z, (L.production N T).value (u.witness h).toState z * h.tail z.1 ∂region N d T) =
    ∫ z, u.temporal h z ∂region N d T := by
  let v := u.witness h
  let g z := L.generator u.val v.toState z +
    (v.H z * h.a z.1 + (L.production N T).value v.toState z * h.tail z.1)
  have hg := (L.generator_integrand u.moving T).integrable v.toState
  have he : Integrable (fun z => v.H z * h.a z.1) (region N d T) :=
    v.entropy.mul_of_top_left (h.weight (base N d)).bounded
  have hk : Integrable (fun z => (L.production N T).value v.toState z * h.tail z.1)
      (region N d T) :=
    ((L.production N T).integrable v.finite).mul_of_top_left (h.tail_weight _).bounded
  have hi : Integrable g (region N d T) := hg.add (he.add hk)
  have heq : (∫ z, g z ∂region N d T) = ∫ z, u.temporal h z ∂region N d T := by
    rw [integral_prod _ hi, integral_prod _ (u.temporal_integrable h)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (u.temporal_integrable h).prod_right_ae] with s hs ht
    have hx := Ioc_subset_Icc_self hs
    have hr := L.remainder_integrable (u.profile_joint h s)
    have hsum (x) : g (s,x) = u.temporal h (s,x) +
        L.remainder (fun y => u.profile h (s,y)) x * h.tail s :=
      L.local_identity u h (z := (s,x)) hx
    simp only [hsum]
    rw [integral_add ht (hr.mul_const _), integral_mul_const,
      L.remainder_zero (u.profile_joint h s), zero_mul, add_zero]
  unfold g at heq
  rw [integral_add hg (show Integrable (fun z => v.H z * h.a z.1 +
    (L.production N T).value v.toState z * h.tail z.1) _ from he.add hk),
    integral_add he hk] at heq
  exact heq

theorem single (hT : 0 ≤ T) :
    L.residual P u (u.witness h).toState +
      (L.production N T).penalty P.S h (u.witness h).toState ≤ 0 := by
  rw [residual, Production.penalty_eq _ _ _ (u.witness h).finite, ← add_sub_assoc,
    add_assoc, L.integrated_identity u h, sub_nonpos]
  exact u.temporal_bound h P hT

end System

end JabinWang.Existence
