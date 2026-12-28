import Checks.MixedShear
import JabinWang.ShearStableFailure
import JabinWang.ShearSiteLowerBounds

/-!
# A viscosity distinction for the same critical background and initial law
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ b : ℝ}

theorem compression_bound :
    SiteBound (drift + criticalCompression) (profile (m := 3) 1 (5/2)) := by
  refine SiteBound.of_sign basis.orthonormal (ae_of_all _ fun x => ?_)
  have hu := congrFun criticalCompression_first x
  unfold fieldComponent at hu
  rw [hu,profile,inverseSquare,one_mul]
  exact mul_nonneg (power_nonneg _ _) (power_nonneg _ _)

theorem critical_probability (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hb : 0 ≤ b) (hd : b < 3) :
    (∃ ρ, ProbabilityData ρ T ∧
      CompactParticleEquation ρ basis (drift + criticalCompression) crossKernel σ T ∧
      ρ 0 =ᵐ[base N 3] initial N 3 b) ↔ b < 5/2 := by
  obtain ⟨A,h⟩ := mixed_input
  have hp := (initial_finite hN (by decide : 0 < 3) hb (by simpa using hd)).1
  exact (site_probability_iff hN hT hσ basis cross_data.1 cross_data.2.1 cross_transverse
    h compression_bound hp).trans (exposure hN one_pos one_pos hb hd)

theorem critical_no_flow (hN : 0 < N) :
    NoFlow basis (drift + criticalCompression) crossKernel (data N) := by
  obtain ⟨A,h⟩ := mixed_input
  have hp := (obstruction hN (parallel_zero 3)).1
  have hx := compression_bound.dominates (profile_dominates _ one_pos _)
  apply (transverse_no_flow_iff hN basis cross_data.1 cross_data.2.1 cross_transverse h hp
    (by norm_num) (by norm_num) (profile_controlled _ _ _) hx).mpr
  exact fun hi => (distinct hN one_pos one_pos).2
    (admissible_of_moment hN hp h.measurable (profile_controlled _ _ _) (by norm_num)
      (by norm_num) hi)

/-- The less singular law admits a solution at every positive viscosity.
Even a probability solution fails at zero viscosity. -/
theorem critical_viscosity (hN : 0 < N) (hT : 0 < T) :
    let F := drift + criticalCompression
    (∀ σ : ℝ, 0 < σ → ∃ ρ w,
      Theorem1Solution (milder N) ρ w basis F compressionRate crossKernel σ σ T) ∧
    ¬ ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ basis F crossKernel 0 T ∧
      ρ 0 =ᵐ[base N 3] milder N := by
  obtain ⟨A,h⟩ := mixed_input
  constructor
  · intro σ hσ
    have hp := (initial_finite (b := 2) hN (by decide : 0 < 3) (by norm_num) (by norm_num)).1
    exact (transverse_criterion hN hT hσ le_rfl basis cross_data.1 cross_data.2.1
      cross_transverse h hp).1.mpr (distinct hN one_pos one_pos).1
  rintro ⟨ρ,hq,he,h₀⟩
  have hu := inviscid_threshold (b := 2) hN (by decide : 0 < 3) (by norm_num) (by norm_num)
    (compression_bound.dominates (profile_dominates _ one_pos _)) hT basis h.divergence.measurable
    (h.transverse.add_shear basis.orthonormal _) cross_transverse hq he h₀
  norm_num at hu

end

end Checks.ShearBoundary

end JabinWang
