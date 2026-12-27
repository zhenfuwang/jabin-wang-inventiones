import JabinWang.ExistenceTimeWeight
import JabinWang.ExistenceProduction

/-!
# Linearity in the entropy test
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J : Type*} [Fintype J] {T : ℝ}

theorem TimeWeight.add_a (h k : TimeWeight T) (s : ℝ) :
    (h.add k).a s = h.a s + k.a s := rfl

theorem TimeWeight.scale_a (h : TimeWeight T) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (h.scale hc).a s = c * h.a s := rfl

namespace Production
variable (P : Production (slab μ T) J) (S : ℝ) (h k : TimeWeight T)
  {v : State (slab μ T) J}

noncomputable def penalty (v : State (slab μ T) J) :=
  P.cost (fun z => h.a z.1) (fun z => h.tail z.1) v + (-(h.tail 0 * S))

theorem penalty_functional : Functional (P.penalty S h) :=
  (P.functional (h.weight μ) (h.tail_weight μ)).add (Observable.const _).functional

theorem penalty_eq (hv : v.FiniteCost) :
    P.penalty S h v = (∫ z, v.H z * h.a z.1 ∂slab μ T) +
      (∫ z, P.value v z * h.tail z.1 ∂slab μ T) - h.tail 0 * S := by
  unfold penalty
  rw [P.cost_eq hv _ (h.tail_weight μ).bounded, sub_eq_add_neg]

theorem penalty_add (hv : v.FiniteCost) :
    P.penalty S (h.add k) v = P.penalty S h v + P.penalty S k v := by
  simp only [P.penalty_eq _ _ hv, TimeWeight.tail_add, TimeWeight.add_a, mul_add]
  erw [integral_add (hv.entropy.mul_of_top_left (h.weight μ).bounded)
      (hv.entropy.mul_of_top_left (k.weight μ).bounded),
    integral_add ((P.integrable hv).mul_of_top_left (h.tail_weight μ).bounded)
      ((P.integrable hv).mul_of_top_left (k.tail_weight μ).bounded)]
  simp only [Pi.mul_apply]
  ring

theorem penalty_scale {c : ℝ} (hc : 0 < c) (hv : v.FiniteCost) :
    P.penalty S (h.scale hc) v = c * P.penalty S h v := by
  simp only [P.penalty_eq _ _ hv, TimeWeight.tail_scale, TimeWeight.scale_a,
    mul_left_comm (v.H _ ) c, mul_left_comm (P.value v _) c, integral_const_mul]
  ring

theorem penalty_zero (hv : v.FiniteCost) {b : ℝ} (hb : 0 < b) :
    P.penalty S (TimeWeight.constant T le_rfl hb) v =
      b * ((∫ z, P.value v z ∂slab μ T) - S) := by
  rw [P.penalty_eq _ _ hv]
  simp only [TimeWeight.tail_constant, mul_zero, add_zero]
  simp only [TimeWeight.constant,
    mul_zero, integral_zero, zero_add, integral_mul_const]
  ring

end Production

end JabinWang.Existence
