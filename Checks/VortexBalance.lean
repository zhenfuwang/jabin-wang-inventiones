import Checks.VortexProfile
import Checks.DelortNull
import JabinWang.Theorem2

/-!
# A stationary C¹ reference for a singular odd kernel

The induced velocity is horizontal by reflection on each transverse
circle. The weak equation follows from periodic integration by parts
and the fact that the density only depends on the vertical coordinate.
-/

namespace JabinWang.Checks.VortexWave
open MeasureTheory Set Real Vortex Inviscid
open scoped ContDiff

theorem kernel : IntegrableKernel (cutoffKernel 1) 0 :=
  (cutoff_correction 1).biot_integrable 1

theorem vertical (x : Cell 2) : cellConvolution (cutoffKernel 1 1) profile x = 0 := by
  obtain ⟨B,hb⟩ := lip.bounded
  have hc : Continuous (fun y => profile (x - y)) :=
    profile_c1.continuous.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => cutoffKernel 1 1 y * profile (x - y)) (torusVolume 2) := by
    simpa only [mul_comm] using (kernel.integrable 1).bdd_mul hc.aestronglyMeasurable
      ⟨B,fun y => hb (x - y)⟩
  rw [convolution_flip (kernel.density 1) periodic, cutoff_radial]
  rw [cutoff_radial] at hi
  exact rotatedRadial_cancel _ 1
    (fun a => exp (signedSquare (sin ((x 1 - a) * (2 * π)))) / Z) hi

noncomputable def density (z : ℝ × Cell 2) := profile z.2

theorem regular : ∃ B C, RegularDensity density (spatialGradient density) 0 B C := by
  obtain ⟨B,hb⟩ := lip.bounded
  obtain ⟨C,hC⟩ := lip.2
  have hs : SelectedDensity (fun _ => profile) density 0 0 B C :=
    ⟨profile_c1.continuous.comp continuous_snd, fun _ => periodic,
      fun z => (positive z.2).le, fun z => hb z.2, fun _ => mass, fun _ => hC.dist_le_mul,
      ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  exact ⟨B, C, hs.regular C.coe_nonneg⟩

theorem zero_transport (q : ℝ) (x : Cell 2) :
    transportSource shearBasis 0 0 (cutoffKernel 1) 0 density (spatialGradient density) (q,x) = 0 := by
  have hv : cellConvolution 0 profile x = 0 := by simp [cellConvolution]
  simp [transportSource, flowVelocity, flowDivergence, Fin.sum_univ_two, spatialGradient,
    density, horizontal, vertical, hv]

theorem flux (q : ℝ) {ψ : Cell 2 → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction profile (functionVelocity (cutoffKernel 1) 0 (fun _ => profile) shearBasis q)
      0 ψ = 0 := by
  obtain ⟨B,C,hr⟩ := regular
  have he := flux_source_pair shearBasis_orthonormal (zero_field _) kernel hr q 0 hψ
  exact he.trans (by simp only [zero_transport, zero_mul, integral_zero, sub_zero])

theorem equation {t : ℝ} (ht : 0 ≤ t) :
    FunctionFluxEquation (cutoffKernel 1) 0 (fun _ => profile) shearBasis 0 t := by
  intro φ hφ hp hc
  have h : Test φ := ⟨hφ, hp⟩
  have hd : Continuous (timeDerivative φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun z => profile z.2 * timeDerivative φ z) (cellWindow 2 0 t) :=
    window_integrable (((profile_c1.continuous.comp continuous_snd).mul hd).locallyIntegrable) _ _
  unfold cellWindow at hi
  have hswap := integral_integral_swap (μ := volume.restrict (Ioc 0 t)) (ν := torusVolume 2)
    (f := fun s x => profile x * timeDerivative φ (s,x)) hi
  simp only [h.time] at hswap
  simp only [fun q => flux q (h.slice q), intervalIntegral.integral_zero, neg_zero]
  rw [intervalIntegral.integral_of_le ht, hswap, ← eq_neg_iff_add_eq_zero, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have ha : ContDiff ℝ ∞ (fun s => φ (s,x)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun q _ => ha.differentiable (by simp) q)
      ((ha.continuous_deriv (by simp)).intervalIntegrable _ _), hc.terminal x, zero_sub, mul_neg]

end JabinWang.Checks.VortexWave
