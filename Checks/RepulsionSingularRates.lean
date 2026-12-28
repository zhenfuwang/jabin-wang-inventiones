import Checks.RepulsionSingular
import Checks.RepulsionChaos

/-!
# Exact finite particle and marginal rates for a genuinely singular system
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Filter Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace Topology

variable {N : ℕ} {σ T s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

/-- The same moving law solves both particle equations. This instance
has no initial entropy or diffusivity error and no L² external current. -/
structure SingularEvolution (ρ : ℝ → (Fin N → Cell 2) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)) (σ T : ℝ) : Prop where
  smooth_model : Proposition1Solution (fun _ => 1) ρ w shearBasis 0 0 (interaction 1) σ σ T
  singular_model : Proposition1Solution (fun _ => 1) ρ w shearBasis
    (shearField singularProfile) 0 singularInteraction σ σ T
  estimate : Theorem1 ρ (fun _ _ => 1) shearBasis (shearField singularProfile)
    0 singularInteraction T σ σ 1
  sharp : SharpEvolution ρ σ T
  drift : ∀ s ∈ Ioc 0 T, ∀ i : Fin N,
    let μ := particleLaw (base N 2) ρ s
    let v := fun z : ℝ × (Fin N → Cell 2) => shearField singularProfile (z.2 i)
    Integrable v μ ∧ ¬ MemLp v 2 μ

theorem singular_matched_rates (hT : 0 < T) (hσ : 0 < σ) :
    NegSobolev singularInteraction ∧ NegSobolev (kernelDiv singularInteraction) ∧
    (¬ DivergenceFreeKernel singularInteraction) ∧
    (¬ ∃ g : Cell 2 → ℝ, Integrable g (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → singularInteraction 0 φ = ∫ x, g x * φ x ∂torusVolume 2) ∧
    BoundedDivergence (shearField singularProfile) 0 shearBasis ∧
    0 < linearLower σ T ∧ 0 < linearUpper T ∧ 0 < lowerRate σ ∧
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)),
      ∀ N, 0 < N → SingularEvolution (P N) (W N) σ T := by
  obtain ⟨P,W,h⟩ := simultaneous 1 hT hσ (EuclideanSpace.basisFun (Fin 2) ℝ)
  refine ⟨singular_mem.1,singular_mem.2,compressible,no_density,shear_line.field,
    linearLower_pos hσ T,linearUpper_pos T,lowerRate_pos hσ,P,W,fun N hn => ?_⟩
  obtain ⟨he,hp,hu⟩ := h N hn
  obtain ⟨hv,ht⟩ := hu _ _ shear_line
  exact ⟨hp,hv,ht,he,fun _ hs => shear_along_particle hv he hs⟩

variable {P : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  (hσ : 0 < σ) (hp : ∀ N, 0 < N → SingularEvolution (P N) (W N) σ T)
  (hs : s ∈ Ioc 0 T)

include hσ hp hs

theorem singular_not_little_o :
    ¬ Tendsto (fun N : ℕ => (N : ℝ≥0∞) * particleKL (torusVolume 2) (P N s) (fun _ => 1))
      atTop (𝓝 0) ∧
    ∀ k, 1 < k → ¬ Tendsto (fun N : ℕ => (N : ℝ≥0∞) *
      marginalError (torusVolume 2) k (P N s) (fun _ => 1)) atTop (𝓝 0) :=
  ⟨not_little_o shearBasis_orthonormal hσ hs (fun N hn => (hp N hn).smooth_model),
    fun _ hk => fixed_not_little_o shearBasis_orthonormal hσ hs
      (fun N hn => (hp N hn).smooth_model) hk⟩

theorem singular_threshold {m : ℕ → ℕ} (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    let R := fun N => (m N:ℝ) / N
    (Tendsto (fun N => marginalError (torusVolume 2) (m N) (P N s) (fun _ => 1))
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto (fun N => intervalMarginalError (m N) (P N) (fun _ _ => 1) T)
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto (fun N => essentialMarginalError (m N) (P N) (fun _ _ => 1) T)
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) :=
  order_iff shearBasis_orthonormal hσ (fun N hn => (hp N hn).smooth_model) hs hm

end Checks.Repulsion

end JabinWang
