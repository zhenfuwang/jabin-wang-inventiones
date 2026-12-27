import JabinWang.InviscidSource
import JabinWang.InviscidFluxTime

/-!
# Recovering the heat balance from equation (2)

Testing the original equation with products is sufficient. The
integrability of the expanded flux follows from the linear bound
for its first order part and bounded spatial weak derivatives.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f D ψ : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {p b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {B c C t σ q u : ℝ}

theorem cellObservation_continuous (hr : RegularDensity p g c B C) (hψ : PeriodicTest ψ) :
    Continuous (cellObservation (Function.curry p) ψ) := by
  refine continuousOn_univ.mp (continuousOn_of_dominated (bound := fun x => B * ‖ψ x‖)
    (fun v _ => ((hr.slices v).continuous.mul hψ.1.continuous).aestronglyMeasurable)
    ?_ (hψ.integrable.norm.const_mul B) ?_)
  · exact fun v _ => ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hr.bounded (v, x)) (norm_nonneg _)
  · exact ae_of_all _ fun x =>
      ((hr.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousOn

theorem interval_pair (hb : LocallyIntegrable b (cellTimeVolume d))
    (hψ : PeriodicTest ψ) (hqu : q ≤ u) :
    IntervalIntegrable (fun v => ∫ x, b (v,x) * ψ x ∂torusVolume d) volume q u :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hqu).mpr
    (window_pair hb hψ q u).integral_prod_left

theorem integral_flux (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C)
    (hb : LocallyIntegrable (transportSource e F f K D p g) (cellTimeVolume d))
    (hψ : PeriodicTest ψ) (hqu : q ≤ u) (σ : ℝ) :
    IntervalIntegrable (fluxObservation K F (Function.curry p) e σ ψ) volume q u ∧
    (∫ v in q..u, fluxObservation K F (Function.curry p) e σ ψ v) =
      (∫ v in q..u, ∫ x, transportSource e F f K D p g (v,x) * ψ x ∂torusVolume d) -
        σ * ∑ j, ∫ v in q..u, ∫ x, g v j x * cellPartial j ψ x ∂torusVolume d := by
  let A := fun (j : Fin d) (v : ℝ) => ∫ x, g v j x * cellPartial j ψ x ∂torusVolume d
  have ha (j) (_ : j ∈ Finset.univ) : IntervalIntegrable (A j) volume q u :=
    interval_pair (b := fun z => g z.1 j z.2) (ψ := cellPartial j ψ)
      (hr.local_grad j) (hψ.partial j) hqu
  have hi : IntervalIntegrable (fun v => ∑ j, A j v) volume q u := by
    rw [show (fun v => ∑ j, A j v) = ∑ j, A j by funext v; rw [Finset.sum_apply]]
    exact
      IntervalIntegrable.sum univ ha
  have hobs : fluxObservation K F (Function.curry p) e σ ψ = fun v =>
      (∫ x, transportSource e F f K D p g (v,x) * ψ x ∂torusVolume d) -
        σ * ∑ j, A j v := funext fun v => flux_source_pair he hF hk hr v σ hψ
  rw [hobs]
  refine ⟨(interval_pair hb hψ hqu).sub (hi.const_mul σ), ?_⟩
  rw [intervalIntegral.integral_sub (interval_pair hb hψ hqu) (hi.const_mul σ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum ha]

theorem heat_balance_of_flux (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C)
    (hb : LocallyIntegrable (transportSource e F f K D p g) (cellTimeVolume d))
    (ht : 0 < t) (h : FunctionFluxEquation K F (Function.curry p) e σ t) :
    HeatBalance p (transportSource e F f K D p g) g σ t := by
  intro ψ hψ q u hq hqu hu
  have hc := cellObservation_continuous hr hψ
  have hi := function_flux_balance h hψ (hc.intervalIntegrable 0 t)
  exact (interior_interval hi ht hc (integral_flux he hF hk hr hb hψ ht.le σ).1
    hq hqu hu).trans (integral_flux he hF hk hr hb hψ hqu σ).2

end JabinWang.Inviscid
