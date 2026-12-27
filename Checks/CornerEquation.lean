import Checks.CornerDensity
import Checks.InviscidHeat

/-!
# A nonsmooth stationary solution tested against vanishing heat flows

Both the weak reference equation and the particle entropy solution
are supplied explicitly. The estimate applies to every positive horizon.
-/

namespace JabinWang.Checks.Corner
open MeasureTheory Set Inviscid
open scoped ContDiff

theorem equation {t : ℝ} (ht : 0 ≤ t) :
    FunctionFluxEquation 0 0 (fun _ => profile) shearBasis 0 t := by
  intro φ hφ hp hc
  have h : Test φ := ⟨hφ, hp⟩
  have hd : Continuous (timeDerivative φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun z => profile z.2 * timeDerivative φ z) (cellWindow 2 0 t) :=
    window_integrable (((lipschitz.continuous.comp continuous_snd).mul hd).locallyIntegrable) _ _
  unfold cellWindow at hi
  have hswap := integral_integral_swap (μ := volume.restrict (Ioc 0 t)) (ν := torusVolume 2)
    (f := fun s x => profile x * timeDerivative φ (s,x)) hi
  simp only [h.time] at hswap
  simp only [cellFluxAction, functionVelocity, Pi.zero_apply, zero_mul, integral_zero,
    zero_smul, Finset.sum_const_zero, add_zero, inner_zero_left, mul_zero, neg_zero,
    intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_of_le ht, hswap, ← eq_neg_iff_add_eq_zero, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have ha : ContDiff ℝ ∞ (fun s => φ (s,x)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun q _ => ha.differentiable (by simp) q)
      ((ha.continuous_deriv (by simp)).intervalIntegrable _ _), hc.terminal x, zero_sub, mul_neg]

theorem comparison {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    LinearEstimate (heatParticles N (1 / N) t) (fun _ => profile)
      (firstOrderConstant 2 (1 / 2) (3 / 2) (2 * 1) (2 * (2 * 1 / (1 / 2)))
        (divergenceSize (0 : Cell 2 → ℝ)) 0 t) (0 + 0) 0 (1 / N) t := by
  obtain ⟨w,hw⟩ := VanishingHeat.function_solution hN ht
  have hk : EssentialKernel (0 : Fin 2 → Cell 2 → ℝ) 0 0 0 :=
    ⟨fun _ => measurable_const, fun _ _ _ => rfl, le_rfl, Or.inl (by simp),
      measurable_const, fun _ _ => rfl, by simp, (integrable_zero 2).divergence.action⟩
  have hu := theorem2_bounded (EuclideanSpace.basisFun (Fin 2) ℝ) (by decide) ht le_rfl
    (by norm_num) (zero_field _) hk (by simp) (sobolev t) (equation ht.le)
    N hN (1 / N) (by positivity) _ w (.of_function hw 0)
  simpa only [Nat.cast_ofNat] using hu

end JabinWang.Checks.Corner
