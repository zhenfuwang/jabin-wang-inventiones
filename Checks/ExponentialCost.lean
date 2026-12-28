import Checks.GreenCost
import JabinWang.ShearUniversalFamily

/-!
# Borderline exponential integrability and small entropy tests
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ a : ℝ}

theorem critical_exponential : ExponentialCost (m := 3) (power 2) := by
  have hg : Speed (power (m := 3) 2) :=
    ⟨power_measurable _ _,power_periodic _,power_integrable (by decide) (by norm_num)⟩
  exact exponential_form hg ((power_form_iff (by decide)).mpr ⟨by norm_num,le_rfl⟩)

theorem supercritical_exponential : ¬ ExponentialCost (m := 3) (profile 1 (5/2)) := by
  rw [exponential_power_iff (speed_of_divergence basis divergence_free)
    (profile_controlled _ _ _) (profile_dominates _ one_pos _) (by norm_num)]
  norm_num

/-- Small total entropy and a pointwise lower bound close to one do
not ensure a weak probability solution, even at a fixed particle count. -/
theorem near_failure (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ p : State N 3 → ℝ, NearUniform p a ∧
      ¬ ∃ ρ, ProbabilityData ρ T ∧
        CompactParticleEquation ρ basis (drift + criticalCompression) crossKernel σ T ∧
        ρ 0 =ᵐ[base N 3] p := by
  obtain ⟨A,h⟩ := mixed_input
  have he := (transverse_near_iff hN hT hσ ha ha' basis cross_data.1 cross_data.2.1
    cross_transverse h).2 compression_bound
  by_contra! hn
  exact supercritical_exponential (he.mp hn)

theorem family_failure (hT : 0 < T) (τ : ℕ → ℝ) (hτ : ∀ N, 0 < N → 0 < τ N)
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ p : ∀ N, State N 3 → ℝ, (∀ N, 0 < N → NearUniform (p N) a) ∧
      Tendsto (fun N => absoluteKL (base N 3) (p N)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → ¬ ∃ ρ, EntropySolution ρ basis (drift + criticalCompression)
        compressionRate crossKernel (τ N) T ∧ ρ 0 =ᵐ[base N 3] p N := by
  obtain ⟨A,h⟩ := mixed_input
  obtain ⟨p,ht,_,hp⟩ := universal_failure h.measurable (h.speed basis).integrable
    supercritical_exponential ha ha' basis
  exact ⟨p,fun N hN => (hp N hN).1,ht,fun N hN =>
    ((hp N hN).2 T hT _ (hτ N hN) _ _ _ cross_transverse).2
      cross_data.1 cross_data.2.1 _ _ _ h⟩

end

end Checks.ShearBoundary

end JabinWang
