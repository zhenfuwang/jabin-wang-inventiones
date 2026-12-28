import Checks.SkewInitial
import JabinWang.SkewRepartition

/-!
# Changing every value of a matrix entry while preserving the two interfaces
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

open Existence InitialShear

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

def offset : Potential 2 where
  coeff j k _ := symplecticEntry (n := 1) j k
  measurable _ _ := measurable_const
  periodic _ _ _ _ := rfl
  skew j k _ := symplectic_skew (n := 1) j k
  size := 1
  nonneg := zero_le_one
  bound j k _ := symplectic_bound (n := 1) j k

theorem shifted : SameDrift (strip.add offset) strip ∧
    (∀ x, (strip.add offset).coeff 0 1 x ≠ strip.coeff 0 1 x) := by
  refine ⟨strip.translate offset (fun _ _ _ => rfl),fun x => ?_⟩
  change strip.coeff 0 1 x + 1 ≠ strip.coeff 0 1 x
  linarith

/-- The reference and particle equations use different potentials.
One choice of paths works simultaneously for every representative. -/
theorem simultaneous_estimates {N : ℕ} {T σ τ : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) :
    ∃ ρ w v q, ρ 0 =ᵐ[base N 2] initial N 1 ∧
      ∀ M : Potential 2, IsPotential K M.coeff →
        Comparison M ρ q w (Lacunary.density σ) v shearBasis (shearField singularProfile)
          0 lineKernel T σ τ (1/2) := by
  obtain ⟨ρ,w,h,_,_,_⟩ := prescribed hN hT hσ hle
  have ha : IsPotential K strip.coeff := distribution ▸ potentialKernel_isPotential _
  have hb : IsPotential K (strip.add offset).coeff :=
    fun j ψ hψ => (ha j ψ hψ).trans (shifted.1 j ψ hψ).symm
  have hh := (shifted.1.reference_iff (Lacunary.reference hσ.le T) hT.le).mpr
    (reference hσ.le hT.le)
  obtain ⟨v,q,hq⟩ := Skew.simultaneous hN hT hσ hle (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 (Lacunary.reference hσ.le T) hb ha hh h.toSolution
    h.selected.prepared.initial
  exact ⟨ρ,w,v,q,h.initial_law,hq⟩

end

end Checks.SkewStrip

end JabinWang
