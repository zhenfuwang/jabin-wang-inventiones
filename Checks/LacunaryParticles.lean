import Checks.LacunaryClassical
import Checks.LacunaryLine
import Checks.TangentialKernel
import JabinWang.StrongChaos
import JabinWang.TensorMarginal

/-!
# Entropy solutions for a line interaction with nonconstant particle densities
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


noncomputable def particles (T τ : ℝ) (N : ℕ) :=
  MovingDensity.law (tensor N (truncation N τ)) T

theorem particles_eq (N : ℕ) (τ : ℝ) (ht : t ∈ Icc 0 T) :
    particles T τ N t = productDensity N (truncation N τ t) :=
  MovingDensity.law_eq _ ht

theorem symmetric (T τ : ℝ) (N : ℕ) : ExchangeableOn (particles T τ N) T :=
  ae_of_all _ fun _ => productDensity_exchangeable _ _ _

theorem trace (hτ : 0 ≤ τ) (T : ℝ) (N : ℕ) :
    JointTraceContinuous (particles T τ N) T :=
  (moving_tensor (trunc_smooth hτ N T) (by norm_num) N).trace

theorem tangent (hτ : 0 ≤ τ) (T : ℝ) (N : ℕ) (s : ℝ) :
    TangentialKernel lineKernel (particles T τ N s) := by
  intro j
  by_cases hj : j = 0
  · subst j
    right
    intro i x
    let u := min T (max 0 s)
    change jointPartial i 0 (productDensity N (truncation N τ u)) x = 0
    rw [(product_partials ((trunc_smooth hτ N T).slice u) x i 0).1,
      flat, Pi.zero_apply, zero_mul]
  · left
    simp [lineKernel, hj]

theorem solution (hT : 0 < T) (hτ : 0 < τ) (N : ℕ) :
    EntropySolution (particles T τ N) shearBasis (shearField singularProfile) 0 lineKernel τ T := by
  have hr := trunc_smooth hτ.le N T
  have hm := moving_tensor hr (by norm_num) N
  have hF := (singularShear_current N).1
  have hi := hm.interior hT.le shearBasis_orthonormal hF
    (tensor_equation hr (pointwise N τ T) N)
  have hh := add_tangential_kernel lineKernel_solenoidal lineKernel_mem shearBasis_orthonormal
    (hm.density hT.le) (tangent hτ.le T N) hi
  exact ⟨_, (hh.weak hT.le).compact hT hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem hF.measurable⟩

end Checks.Lacunary

end JabinWang
