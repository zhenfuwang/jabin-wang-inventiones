import JabinWang.ShearMultiplier
import Checks.ShearCritical

/-!
# Universal existence beyond the external multiplier condition
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ : ℝ}

/-- The inverse-distance endpoint is a multiplier. An arbitrarily small
positive multiple of the power 3/2 is not, yet every initial law works. -/
theorem planar_separation (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ) {c : ℝ} (hc : 0 < c) :
    FieldMultiplier (field planarBasis (profile c 1)) planarBasis ∧
      ¬ FieldMultiplier (field planarBasis (profile c (3/2))) planarBasis ∧
      ∀ p : State N 2 → ℝ, FiniteEntropyDensity (base N 2) p →
        ∃ ρ w, Solution p ρ w planarBasis (profile c (3/2)) 0 σ σ T := by
  have hm : 0 < 2 := by decide
  rw [profile_multiplier_iff hm planarBasis.orthonormal hc,
    profile_multiplier_iff hm planarBasis.orthonormal hc]
  refine ⟨by norm_num,by norm_num,all_planar hn ht hs NegSobolev.zero
    DivergenceFreeKernel.zero.div_mem (parallel_zero 2) _
    (profile_divergence hm ?_ planarBasis.orthonormal c)⟩
  norm_num

/-- In dimension four the two thresholds and the regime without
universal existence occur for one and the same compressible kernel. -/
theorem three_regimes (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ) :
    ¬ DivergenceFreeKernel interaction ∧
    FieldMultiplier (field basis (profile 1 1)) basis ∧
    ¬ FieldMultiplier (field basis (profile 1 2)) basis ∧
    (∀ p : State N 3 → ℝ, FiniteEntropyDensity (base N 3) p →
      ∃ ρ w, Solution p ρ w basis (profile 1 2) interaction σ σ T) ∧
    ¬ (∀ p : State N 3 → ℝ, FiniteEntropyDensity (base N 3) p →
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ basis drift interaction σ T ∧
        ρ 0 =ᵐ[base N 3] p) := by
  have hm : 0 < 3 := by decide
  obtain ⟨hd,hp,hq⟩ := critical_example hn ht hs
  rw [profile_multiplier_iff hm basis.orthonormal one_pos,
    profile_multiplier_iff hm basis.orthonormal one_pos]
  exact ⟨hd,by norm_num,by norm_num,hp,hq⟩

end

end Checks.ShearBoundary

end JabinWang
