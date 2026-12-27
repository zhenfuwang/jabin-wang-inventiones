import Checks.TwoModesHeat
import Checks.TangentialKernel
import JabinWang.StrongChaos
import JabinWang.TensorMarginal

/-!
# A family of product laws for the singular particle equation
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

noncomputable def particles (a T : ℝ) (N : ℕ) :=
  MovingDensity.law (tensor N (profile a)) T

theorem particles_eq (a : ℝ) (N : ℕ) (hs : s ∈ Icc 0 T) :
    particles a T N s = productDensity N (profile a s) :=
  MovingDensity.law_eq _ hs

theorem symmetric (a T : ℝ) (N : ℕ) : ExchangeableOn (particles a T N) T :=
  ae_of_all _ fun _ => productDensity_exchangeable _ _ _

theorem trace (ha : 0 ≤ a) (hb : a ≤ 1) (T : ℝ) (N : ℕ) :
    JointTraceContinuous (particles a T N) T :=
  (moving_tensor (smooth ha hb T) (by norm_num) N).trace

theorem tangent (ha : 0 ≤ a) (hb : a ≤ 1) (T : ℝ) (N : ℕ) (s : ℝ) :
    TangentialKernel lineKernel (particles a T N s) := by
  intro j
  by_cases hj : j = 0
  · subst j
    right
    intro i x
    let t := min T (max 0 s)
    change jointPartial i 0 (productDensity N (profile a t)) x = 0
    rw [(product_partials (profile_test ha hb t) x i 0).1, horizontal, Pi.zero_apply, zero_mul]
  · left
    simp [lineKernel, hj]

theorem solution (hT : 0 < T) (ha : 0 ≤ a) (hb : a ≤ 1) (N : ℕ) :
    EntropySolution (particles a T N) shearBasis (shearField singularProfile) 0 lineKernel 1 T := by
  have hr := smooth ha hb T
  have hm := moving_tensor hr (by norm_num) N
  have hF := (singularShear_current N).1
  have hi := hm.interior hT.le shearBasis_orthonormal hF
    (tensor_equation hr (shear_equation a T) N)
  have hh := add_tangential_kernel lineKernel_solenoidal lineKernel_mem shearBasis_orthonormal
    (hm.density hT.le) (tangent ha hb T N) hi
  exact ⟨_, (hh.weak hT.le).compact hT zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem hF.measurable⟩

end JabinWang.Checks.TwoModes
