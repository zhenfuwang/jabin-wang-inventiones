import Checks.InitialShearEvolution
import JabinWang.RandomLabelEnergy
import JabinWang.VersionErrors
import JabinWang.TraceSupremum
import JabinWang.StrongChaos

/-!
# Time-independent entropy and marginal bounds with singular initial current
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

open Existence Repulsion Filter

variable {μ : ℝ → Config N 2 → ℝ}
  {v : Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2)}

noncomputable def cost (σ : ℝ) := 1 - log 2 + 1 / σ

theorem bias_nonneg : 0 ≤ 1 - log 2 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cost_pos (hσ : 0 < σ) : 0 < cost σ :=
  add_pos_of_nonneg_of_pos bias_nonneg (one_div_pos.mpr hσ)

theorem diagonal_period (z : Cell 2) :
    Function.Periodic (potential (N := N) (1 : Fin 2)) (fun _ => z) := by
  intro x
  simp only [potential,gibbsEnergy,Pi.add_apply,add_sub_add_right_eq_sub]

variable (h : Evolution ρ w σ T) (hN : 0 < N) (hσ : 0 < σ)

include h hN hσ

/-- The bound depends neither on the horizon nor on a size of the
singular field or the singular part of the kernel. -/
theorem Evolution.kl (hs : s ∈ Icc 0 T) :
    particleKL (torusVolume 2) (ρ s) (fun _ => 1) ≤ ENNReal.ofReal (cost σ / N) := by
  obtain ⟨B,_,hb⟩ := (repulsive_pair (1 : Fin 2)).split
  have hg : ReversibleInteraction (interaction (1 : Fin 2))
      (gibbsKernel (repulsiveCosine 1)) (potential (N := N) 1) B :=
    ⟨hb,potential_test 1,fun i j => partial_eq 1 j i⟩
  have hp : Proposition1Solution (randomLabel N (fun y : Cell 2 => profile (y 1)))
      ρ w shearBasis 0 0 (interaction 1) σ σ T := h.comparison
  have hx := hp.randomLabel_kl hN hσ shearBasis_orthonormal hg diagonal_period
    (centered hN 1) (ceiling 1) (profile_measurable.comp (measurable_pi_apply 1))
    (fun y => profile_nonneg (y 1)) (site 1).1 hs
  rw [(site 1).2,ENNReal.toReal_ofReal bias_nonneg] at hx
  exact hx

theorem Evolution.error (hs : s ∈ Icc 0 T) (hk : 0 < k) :
    marginalError (torusVolume 2) k (ρ s) (fun _ => 1) ≤
      ENNReal.ofReal (√(2 * k * cost σ) / √N) := by
  have he := h.solution.symmetric (InitialShear.symmetric N 1) s hs
  have hh := he.marginalError_le hk (ae_of_all _ (h.solution.nonneg s)) (h.solution.mass s hs)
    h.solution.measurable.of_uncurry_left (r := fun _ => 1) (fun _ => one_pos)
    measurable_const (by simp)
  rw [← marginalError_rate_constant k N (cost_pos hσ).le]
  exact hh.trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (h.kl hN hσ hs)
    (by positivity)) (by norm_num))

theorem Evolution.bounds (hT : 0 < T) (hv : ParticleVersion μ ρ T) :
    essentialKL μ (fun _ _ => 1) T = intervalKL ρ (fun _ _ => 1) T ∧
    intervalKL ρ (fun _ _ => 1) T ≤ ENNReal.ofReal (cost σ / N) ∧
    ∀ k, 0 < k →
      essentialMarginalError k μ (fun _ _ => 1) T = intervalMarginalError k ρ (fun _ _ => 1) T ∧
      intervalMarginalError k ρ (fun _ _ => 1) T ≤ ENNReal.ofReal (√(2 * k * cost σ) / √N) := by
  obtain ⟨_,htr⟩ := h.solution.traces
  have hr : ReferenceVersion (fun _ _ => 1) (fun _ _ => 1) T 1 (d := 2) :=
    ⟨uniformTraceReference 2 T,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  refine ⟨(hv.essential_kl le_rfl _).trans
      (htr.intervalKL_eq hT hN hr (hv.symm.trans hv)).symm,
    iSup₂_le (fun _ hs => h.kl hN hσ hs), fun k hk => ⟨?_,iSup₂_le fun _ hs => h.error hN hσ hs hk⟩⟩
  exact (hv.essential_error le_rfl _ k).trans
    (htr.intervalMarginalError_eq h.solution.toProbabilityData hr k).symm

end Checks.InitialShear

end JabinWang
