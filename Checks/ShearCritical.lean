import JabinWang.ShearDimension
import Checks.ShearGeneral

/-!
# Endpoint tests in physical dimensions three and four
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ : ℝ}

def planarBasis := EuclideanSpace.basisFun (Fin 3) ℝ

theorem all_planar (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ) {κ : KernelDistribution 3}
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hp : Parallel (m := 2) κ) :
    ∀ g : Cell 2 → ℝ, BoundedDivergence (field planarBasis g) 0 planarBasis →
      ∀ p : State N 2 → ℝ, FiniteEntropyDensity (base N 2) p →
        ∃ ρ w, Solution p ρ w planarBasis g κ σ σ T :=
  ((dimension_iff hn ht hs le_rfl planarBasis hk hd hp one_pos).1).mpr (by decide)

/-- A nonuniform longitudinal distribution and infinite mean speed at
the initial time are compatible with integrable current on the slab. -/
theorem planar_example (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ) :
    let p := tilted N 2 1
    let g := profile (m := 2) 1 (3/2)
    let F := field planarBasis g
    ¬ Lifted p ∧
      (∀ i : Fin N, ¬ Integrable (fun x => ‖F (x i)‖) (lawOfDensity (base N 2) p)) ∧
      ∃ ρ w, Solution p ρ w planarBasis g 0 σ σ T ∧ ParticleCurrent ρ F T ∧
        Theorem1 ρ (fun _ _ => 1) planarBasis F 0 0 T σ σ 1 := by
  have hm : 0 < 2 := by decide
  have hb : (1:ℝ) < (↑(2:ℕ) : ℝ) := by norm_num
  have ha : (3:ℝ)/2 < (↑(2:ℕ) : ℝ) := by norm_num
  obtain ⟨ρ,w,h⟩ := all_planar hn ht hs NegSobolev.zero DivergenceFreeKernel.zero.div_mem
    (parallel_zero 2) _ (profile_divergence hm ha planarBasis.orthonormal 1)
    _ (tilted_finite hn hm zero_le_one hb).1
  refine ⟨tilted_not_lifted hn hm zero_le_one hb,fun i => ?_,ρ,w,h,h.current,h.uniform⟩
  exact mt (tilted_speed hm (by norm_num : (0:ℝ) ≤ 3/2) zero_le_one hb one_pos
    planarBasis.orthonormal i).mp (by norm_num)

theorem critical_example (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ) :
    ¬ DivergenceFreeKernel interaction ∧
    (∀ p : State N 3 → ℝ, FiniteEntropyDensity (base N 3) p →
      ∃ ρ w, Solution p ρ w basis (profile 1 2) interaction σ σ T) ∧
    ¬ (∀ p : State N 3 → ℝ, FiniteEntropyDensity (base N 3) p →
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ basis drift interaction σ T ∧
        ρ 0 =ᵐ[base N 3] p) := by
  obtain ⟨hk,hd,hp⟩ := admissible_kernel
  have hm : 2 < 3 := by decide
  have ha : (2:ℝ) < (↑(3:ℕ) : ℝ) := by norm_num
  have hv : (5:ℝ)/2 < (↑(3:ℕ) : ℝ) := by norm_num
  have h₁ := universal_iff hm hn ht hs le_rfl basis hk hd hp
    (profile_divergence (by decide) ha basis.orthonormal 1)
    (profile_controlled _ _ _) (profile_dominates _ one_pos _) ha
  have h₂ := universal_iff hm hn ht hs le_rfl basis hk hd hp
    (profile_divergence (by decide) hv basis.orthonormal 1)
    (profile_controlled _ _ _) (profile_dominates _ one_pos _) hv
  exact ⟨compressible, h₁.1.mpr le_rfl, mt h₂.2.mp (by norm_num)⟩

end

end Checks.ShearBoundary

end JabinWang
