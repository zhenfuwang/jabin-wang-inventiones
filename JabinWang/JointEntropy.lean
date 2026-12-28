import JabinWang.JointDistance

/-!
# Total entropy and dissipation for incompressible particle systems
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {N d : ℕ} {T σ s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}

local notation "ν" => Measure.pi (fun _ : Fin N => torusVolume d)

noncomputable def intervalAbsoluteKL (ρ : ℝ → (Fin N → Cell d) → ℝ) (T : ℝ) :=
  ⨆ s ∈ Icc 0 T, absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s)

noncomputable def intervalJointError (ρ : ℝ → (Fin N → Cell d) → ℝ) (T : ℝ) :=
  ⨆ s ∈ Icc 0 T, eLpNorm (ρ s - fun _ => (1 : ℝ)) 1 (Measure.pi fun _ => torusVolume d)

namespace ClosedEntropySolution

section

variable (h : ClosedEntropySolution ρ w e F 0 κ σ T)
include h

/-- Keeping the full coefficient in (8) controls the unnormalized
entropy and the entire Fisher integral at the same time. -/
theorem total_dissipation (hd : DivergenceFreeKernel κ) (hs : s ∈ Icc 0 T) :
    absoluteKL ν (ρ s) + ENNReal.ofReal σ * totalFisher ρ w s ≤ absoluteKL ν (ρ 0) := by
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
  simpa [ExtendedDissipation, liftSum, hd.particle_divergence] using h.inequality s hs

theorem total_entropy (hd : DivergenceFreeKernel κ) (hT : 0 ≤ T) :
    intervalAbsoluteKL ρ T = absoluteKL ν (ρ 0) := by
  exact le_antisymm (iSup₂_le fun s hs => (le_add_right le_rfl).trans
    (h.total_dissipation hd hs)) (le_iSup₂_of_le 0 (left_mem_Icc.mpr hT) le_rfl)

end

variable {f : Cell d → ℝ} (h : ClosedEntropySolution ρ w e F f κ σ T)
include h

theorem joint_bound (hN : 0 < N) :
    intervalJointError ρ T ≤ (2 * intervalAbsoluteKL ρ T) ^ (1 / 2 : ℝ) := by
  refine iSup₂_le fun s hs => (joint_uniform_le hN h.measurable.of_uncurry_left
    (ae_of_all _ (h.nonneg s)) (h.mass s hs)).trans ?_
  exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (le_iSup₂_of_le s hs le_rfl)
    (zero_le _)) (by norm_num)

theorem all_marginals (j : ℕ) :
    intervalMarginalError j ρ (fun _ _ => 1) T ≤ intervalJointError ρ T := by
  refine iSup₂_le fun s hs => le_iSup₂_of_le s hs ?_
  have hu : productDensity N (fun _ : Cell d => (1 : ℝ)) = fun _ => 1 := by
    funext x
    simp [productDensity]
  have hh := marginalError_le_joint j h.measurable.of_uncurry_left (h.mass s hs)
    (r := fun _ => 1) measurable_const (by simp)
  rwa [hu] at hh

end ClosedEntropySolution

end JabinWang
