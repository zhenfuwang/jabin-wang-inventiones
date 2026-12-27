import Checks.LacunaryProduct

/-!
# Entropy solutions for a line interaction with nonconstant particle densities
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


noncomputable def particles (T τ : ℝ) (N : ℕ) :=
  truncatedLaw T τ N N

theorem particles_eq (N : ℕ) (τ : ℝ) (ht : t ∈ Icc 0 T) :
    particles T τ N t = productDensity N (truncation N τ t) :=
  truncatedLaw_eq N N τ ht

theorem symmetric (T τ : ℝ) (N : ℕ) : ExchangeableOn (particles T τ N) T :=
  truncated_symmetric T τ N N

theorem trace (hτ : 0 ≤ τ) (T : ℝ) (N : ℕ) :
    JointTraceContinuous (particles T τ N) T :=
  truncated_trace hτ T N N

theorem tangent (hτ : 0 ≤ τ) (T : ℝ) (N : ℕ) (s : ℝ) :
    TangentialKernel lineKernel (particles T τ N s) :=
  truncated_tangent hτ T N N s

theorem solution (hT : 0 < T) (hτ : 0 < τ) (N : ℕ) :
    EntropySolution (particles T τ N) shearBasis (shearField singularProfile) 0 lineKernel τ T :=
  truncated_solution hT hτ N N

end Checks.Lacunary

end JabinWang
