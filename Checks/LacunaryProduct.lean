import Checks.LacunaryClassical
import Checks.LacunaryLine
import Checks.TangentialKernel
import JabinWang.StrongChaos
import JabinWang.TensorMarginal

/-!
# Independent choices of particle count and Fourier cutoff
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


noncomputable def truncatedLaw (T τ : ℝ) (m N : ℕ) :=
  MovingDensity.law (tensor N (truncation m τ)) T

theorem truncatedLaw_eq (m N : ℕ) (τ : ℝ) (ht : t ∈ Icc 0 T) :
    truncatedLaw T τ m N t = productDensity N (truncation m τ t) :=
  MovingDensity.law_eq _ ht

theorem truncated_symmetric (T τ : ℝ) (m N : ℕ) : ExchangeableOn (truncatedLaw T τ m N) T :=
  ae_of_all _ fun _ => productDensity_exchangeable _ _ _

theorem truncated_trace (hτ : 0 ≤ τ) (T : ℝ) (m N : ℕ) :
    JointTraceContinuous (truncatedLaw T τ m N) T :=
  (moving_tensor (trunc_smooth hτ m T) (by norm_num) N).trace

theorem truncated_tangent (hτ : 0 ≤ τ) (T : ℝ) (m N : ℕ) (s : ℝ) :
    TangentialKernel lineKernel (truncatedLaw T τ m N s) := by
  intro j
  by_cases hj : j = 0
  · subst j
    right
    intro i x
    let u := min T (max 0 s)
    change jointPartial i 0 (productDensity N (truncation m τ u)) x = 0
    rw [(product_partials ((trunc_smooth hτ m T).slice u) x i 0).1,
      flat, Pi.zero_apply, zero_mul]
  · left
    simp [lineKernel, hj]

theorem truncated_solution (hT : 0 < T) (hτ : 0 < τ) (m N : ℕ) :
    EntropySolution (truncatedLaw T τ m N) shearBasis (shearField singularProfile) 0 lineKernel τ T := by
  have hr := trunc_smooth hτ.le m T
  have hm := moving_tensor hr (by norm_num) N
  have hF := (singularShear_current N).1
  have hi := hm.interior hT.le shearBasis_orthonormal hF
    (tensor_equation hr (pointwise m τ T) N)
  have hh := add_tangential_kernel lineKernel_solenoidal lineKernel_mem shearBasis_orthonormal
    (hm.density hT.le) (truncated_tangent hτ.le T m N) hi
  exact ⟨_, (hh.weak hT.le).compact hT hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem hF.measurable⟩

end Checks.Lacunary

end JabinWang
