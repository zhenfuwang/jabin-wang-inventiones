import Checks.RepulsionUnique
import Checks.RepulsionSingularRates

/-!
# Uniqueness with a singular interaction and a shear outside L²
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

open PeriodicFlow

variable {N : ℕ} {σ T s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

/-- All the solutions of Definition 2 with independent uniform initial
data have the same law, the same weak gradient and the same sharp rates.
Failure of square integrability is a property of the original law, on
every positive time prefix. -/
theorem singular_well_posed (hT : 0 < T) (hσ : 0 < σ) :
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)),
      ∀ N, 0 < N → SingularEvolution (P N) (W N) σ T ∧
        ExactSolution (Retained (singleAxis 1)) (P N) (P N) (W N) shearBasis
          (shearField singularProfile) 0 singularInteraction 0
          (gibbsKernel (repulsiveCosine 1)) σ T ∧
        ∀ ρ w, CompactEntropySolution ρ w shearBasis (shearField singularProfile) 0
          singularInteraction σ T → ρ 0 =ᵐ[base N 2] (fun _ => 1) →
          Identifies ρ (P N) w (W N) T ∧ SharpTraces ρ σ T ∧
          ∀ s ∈ Ioc 0 T, ∀ i : Fin N,
            let μ := particleLaw (base N 2) ρ s
            let v := fun z : ℝ × (Fin N → Cell 2) => shearField singularProfile (z.2 i)
            Integrable v μ ∧ ¬ MemLp v 2 μ := by
  obtain ⟨P,W,h⟩ := simultaneous_unique (EuclideanSpace.basisFun (Fin 2) ℝ) 1 hT hσ
  refine ⟨P,W,fun N hn => ?_⟩
  obtain ⟨he,hp,hu⟩ := h N hn
  obtain ⟨hv,ht,hx,hq⟩ := hu _ _ shear_line
  have ha : SingularEvolution (P N) (W N) σ T :=
    ⟨hp,hv,ht,he,fun _ hs => shear_along_particle hv he hs⟩
  refine ⟨ha,hx,fun ρ w hρ hi => ?_⟩
  obtain ⟨hi,hs⟩ := hq ρ w hρ hi
  refine ⟨hi,hs,fun s ht i => ?_⟩
  dsimp only
  rw [hi.version.law ht.2]
  exact ha.drift s ht i

end Checks.Repulsion

end JabinWang
