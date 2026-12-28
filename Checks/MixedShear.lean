import Checks.TransverseMotion
import Checks.FormSeparation
import JabinWang.ShearMixedFamily
import JabinWang.ShearMixedPower
import JabinWang.KernelAddition

/-!
# Sharp initial data with compression and a distributional interaction
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {σ T b : ℝ} {τ : KernelDistribution 4}

theorem mixed_input :
    ∃ A, Perturbation (m := 3) (profile 1 (5/2)) criticalCompression basis compressionRate A := by
  obtain ⟨A,hA,_⟩ := TransverseField.of_top basis.orthonormal transverseCompression_top
  exact ⟨A,Perturbation.of_speed basis.orthonormal (speed_of_divergence basis divergence_free)
    criticalCompression_div (hA.add_shear basis.orthonormal (power 2)) criticalCompression_form⟩

theorem mixed_beyond_form : ¬ FormMultiplier (fun x => ‖(drift + criticalCompression) x‖) := by
  obtain ⟨A,h⟩ := mixed_input
  intro he
  have hf := (Shear.form_iff (by decide : 0 < 3) h.measurable
    (profile_controlled _ _ _) (profile_dominates _ one_pos _)).mp ((h.form_iff basis).mp he)
  norm_num at hf

/-- The inverse-square background is critical. A change of the initial
bias alone switches from existence with uniform control to nonexistence. -/
theorem mixed_separation (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hk : NegSobolev τ) (hd : NegSobolev (kernelDiv τ)) (ha : Parallel (m := 3) τ) :
    let F := drift + criticalCompression
    let κ := crossKernel + τ
    (∃ ρ w, Theorem1Solution (milder N) ρ w basis F compressionRate κ σ σ T ∧
      ShiftedControl (milder N) ρ T (currentCoefficient N κ compressionRate σ T)) ∧
    ¬ ∃ ρ, EntropySolution ρ basis F compressionRate κ σ T ∧ ρ 0 =ᵐ[base N 3] data N := by
  obtain ⟨A,h⟩ := mixed_input
  have hκ := cross_data.1.add hk
  have hκd : NegSobolev (kernelDiv (crossKernel + τ)) := by
    rw [kernelDiv_add]
    exact cross_data.2.1.add hd
  have hc := cross_transverse.add_parallel ha
  have hh := distinct hN one_pos one_pos
  have hp := (initial_finite (b := 2) hN (by decide : 0 < 3) (by norm_num) (by norm_num)).1
  have hq := (obstruction hN (parallel_zero 3)).1
  exact ⟨transverse_existence hN hT hσ le_rfl basis hκ hκd hc h hp hh.1,
    fun he => hh.2 ((transverse_criterion hN hT hσ le_rfl basis hκ hκd hc h hq).2.mp he)⟩

theorem mixed_probability (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hb : 0 ≤ b) (hd : b < 3) :
    (∃ ρ, ProbabilityData ρ T ∧
      CompactParticleEquation ρ basis (drift + transverseCompression) crossKernel σ T ∧
      ρ 0 =ᵐ[base N 3] initial N 3 b) ↔ b < 5/2 := by
  have hg := speed_of_divergence basis divergence_free
  obtain ⟨A,h⟩ := Perturbation.of_top basis.orthonormal drift_compression hg.measurable
    hg.periodic transverseCompression_top
  have hp := (initial_finite hN (by decide : 0 < 3) hb (by simpa using hd)).1
  exact (transverse_probability_iff hN hT hσ basis cross_data.1 cross_data.2.1 cross_transverse
    h transverseCompression_top hp).trans (exposure hN one_pos one_pos hb hd)

end

end Checks.ShearBoundary

end JabinWang
