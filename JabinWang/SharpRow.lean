import JabinWang.ShiftedSquare
import JabinWang.Theorem3AE

/-!
# The optimal exponential constant with a distinguished particle
-/

namespace JabinWang
open MeasureTheory Real ProbabilityTheory
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {ψ : X → X → ℝ} {B d : ℝ} {N : ℕ}

omit [IsProbabilityMeasure μ] in
theorem interaction_observable (hψ : Measurable (Function.uncurry ψ))
    (hb : ∀ x y, |ψ x y| ≤ B) (a : Fin N) :
    BoundedObservable (interactionEnergy ψ a) := by
  have he (i : Fin N) : BoundedObservable (fun x : Fin N → X => ψ (x a) (x i)) :=
    ⟨hψ.comp (show Measurable (fun x : Fin N → X => (x a,x i)) from
      (measurable_pi_apply a).prodMk (measurable_pi_apply i)),B,fun _ => hb _ _⟩
  have hf : BoundedObservable (fun x : Fin N → X => ∑ i, ψ (x a) (x i)) := by
    simpa only [div_one] using BoundedObservable.sum_div he 1
  simpa only [interactionEnergy,inv_mul_eq_div] using ((hf.pow 2).const_mul (N : ℝ)⁻¹)

theorem interactionEnergy_sharp (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (hc : ∀ z, ∫ y, ψ z y ∂μ = 0)
    (hs : 2 * B ^ 2 < 1) (a : Fin N) :
    (∫ x, exp (interactionEnergy ψ a x) ∂Measure.pi fun _ => μ) ≤
      1 / √(1 - 2 * B ^ 2) := by
  cases N with
  | zero => exact Fin.elim0 a
  | succ n =>
    let m := Measure.pi fun _ : Fin n => μ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => X) a).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) a).symm
    have hi := (interaction_observable hψ hb a).exponential.integrable
      (Measure.pi fun _ => μ)
    have hj : Integrable (fun z => exp (interactionEnergy ψ a (e z))) (μ.prod m) :=
      he.integrable_comp_of_integrable hi
    have hx (z : X) (x : Fin n → X) :
        interactionEnergy ψ a (e (z,x)) =
          (ψ z z + tensorSum n (ψ z) x) ^ 2 / (n + 1 : ℝ) := by
      simp only [interactionEnergy,e,tensorSum,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succAbove _ a,Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove,Nat.cast_add,Nat.cast_one]
    rw [← he.integral_comp',integral_prod _ hj]
    refine (integral_mono hj.integral_prod_left (integrable_const (1 / √(1 - 2 * B ^ 2)))
      (fun z => ?_)).trans_eq (by simp)
    simp_rw [hx]
    exact shifted_square_bound n (show Measurable (ψ z) from hψ.comp measurable_prodMk_left)
      hB (hb z) (hc z) (hb z z) hs

/-- The optimal bound in (22) for almost everywhere centered rows.
The sampling law controls off-diagonal and diagonal entries separately. -/
theorem theorem3_subcritical (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ᵐ z ∂μ.prod μ, |ψ z.1 z.2| ≤ B) (hd : ∀ᵐ x ∂μ, |ψ x x| ≤ B)
    (hc : ∀ᵐ z ∂μ, ∫ y, ψ z y ∂μ = 0)
    (hs : 2 * B ^ 2 < 1) (a : Fin N) :
    Integrable (fun x => exp (interactionEnergy ψ a x)) (Measure.pi fun _ => μ) ∧
    (∫ x, exp ((1 / (N : ℝ)) * ∑ i, ∑ j, ψ (x a) (x i) * ψ (x a) (x j))
      ∂Measure.pi fun _ => μ) ≤ 1 / √(1 - 2 * B ^ 2) := by
  obtain ⟨f,hf,hbound,hcent,hprod,hdiag⟩ := exists_bounded_centered_version hψ hB hb hd hc
  have he : (fun x => exp (interactionEnergy ψ a x)) =ᵐ[Measure.pi fun _ => μ]
      (fun x => exp (interactionEnergy f a x)) :=
    (interactionEnergy_congr_ae hprod hdiag a).mono fun _ hx => congrArg exp hx
  simp_rw [← interactionEnergy_eq_double_sum]
  exact ⟨((interaction_observable hf hbound a).exponential.integrable _).congr he.symm,
    (integral_congr_ae he).trans_le (interactionEnergy_sharp hf hB hbound hcent hs a)⟩

end JabinWang
