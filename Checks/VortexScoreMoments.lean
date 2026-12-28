import Checks.WeightedVortex
import JabinWang.Theorem2Moments

/-!
# Moment estimates with unequal diffusivities for a nonsmooth stationary vortex
-/

namespace JabinWang

open MeasureTheory Real Set FirstOrder Inviscid Vortex
open scoped ENNReal

namespace Checks.VortexWave
open VortexHeat

theorem moment_data :
    ∃ G M, ∀ T, MomentReference (fun _ => profile) T G M := by
  obtain ⟨G,hG,hg⟩ := log_moments
  obtain ⟨M,hM,hh⟩ := hessian
  have hw := hg.weighted lip (ae_eq_refl _) (fun x => (positive x).le) periodic
  exact ⟨G,M,fun _ => ⟨(profile_c1.continuous.comp continuous_snd).measurable,
    periodic,mass,ae_of_all _ fun _ => ae_of_all _ fun x => (positive x).le,
    ae_of_all _ fun _ => mass,ae_of_all _ fun _ => hw,ae_of_all _ fun _ => hh,hG,hM⟩⟩

theorem uniform_viscous (N : ℕ) {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) :
    WeakSolution (N := N) (fun _ _ => 1) 0 shearBasis 0 0 exceptional spike 1 τ T := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hR := cutoff_correction 1
  have hk : NegSobolev K := hR.biot_mem 1
  have hd : DivergenceFreeKernel K := hR.biot_divergence 1
  have hu := uniform_solenoidal_closed N hT hτ e hk hd (zero_field e)
  have h0 : absoluteKL (jointVolume N 2) (fun _ => 1) ≠ ∞ := by
    simp [absoluteKL,densityKL]
  have hw := (biotSavart_entropy_iff (ρ := fun _ (_ : Fin N → Cell 2) => 1) (α := 1)
    hT hτ e hR (zero_field e) h0).mpr hu.toCompactEntropySolution
  have hs := WeakSolution.of_function hw 1
  exact ⟨hs.toEnergyPath.congr_div spike_ae,
    Or.inl (functionEquation_congr hw.equation shearBasis_orthonormal exceptional_ae),hs.gradient⟩

/-- The same two moment constants control every positive particle viscosity
and the inviscid law, although the logarithmic gradient has a corner. -/
theorem moment_mismatch :
    (¬ DifferentiableAt ℝ (cellPartial 1 (fun x => log (profile x))) 0) ∧
    ∃ G M, ∀ T, 0 < T → ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ →
      LinearEstimate (N := N) (fun _ _ => 1) (fun _ => profile)
        (momentComparisonConstant 2 G M (divergenceSize (0 : Cell 2 → ℝ)) 0 T) 1 0 τ T := by
  obtain ⟨G,M,hr⟩ := moment_data
  refine ⟨log_corner,G,M,?_⟩
  intro T hT N hN τ hτ
  have hw : WeakSolution (N := N) (fun _ _ => 1) 0 shearBasis 0 0 exceptional spike 1 τ T := by
    rcases hτ.eq_or_lt with h | h
    · subst τ
      exact exceptional_particle N hT
    exact uniform_viscous N hT h
  have he := functionFlux_congr (equation hT.le) exceptional_ae
  simpa only [add_zero] using theorem2_moments (EuclideanSpace.basisFun (Fin 2) ℝ)
    (by decide) hT le_rfl (zero_field _) exceptional_kernel (hr T) he N hN τ hτ _ _ hw

end Checks.VortexWave
end JabinWang
