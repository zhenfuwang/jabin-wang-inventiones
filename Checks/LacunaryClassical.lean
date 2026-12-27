import Checks.LacunaryTruncation
import Checks.Drift.Shear
import JabinWang.SmoothReferenceFlux

/-!
# The classical equation for the finite modes
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


open Finset

theorem partial_sum (j : Fin 2) {f : ℕ → Cell 2 → ℝ} (hf : ∀ n, PeriodicTest (f n))
    (a : ℕ → ℝ) (m : ℕ) :
    cellPartial j (fun x => ∑ n ∈ range m, a n * f n x) =
      fun x => ∑ n ∈ range m, a n * cellPartial j (f n) x := by
  funext x
  have hd (n : ℕ) := (((hf n).1.differentiable (by simp) x).hasFDerivAt.const_mul (a n))
  have he := HasFDerivAt.fun_sum (u := range m) fun n _ => hd n
  rw [cellPartial, he.fderiv, ContinuousLinearMap.sum_apply]
  rfl

theorem trunc_partial (m : ℕ) (σ t : ℝ) (j : Fin 2) :
    cellPartial j (truncation m σ t) =
      fun x => ∑ n ∈ range m, weight σ t n * cellPartial j (wave n) x := by
  rw [← partial_sum j test]
  ext x
  unfold cellPartial truncation
  rw [fderiv_const_add]

theorem flat (m : ℕ) (σ t : ℝ) : cellPartial 0 (truncation m σ t) = 0 := by
  ext x
  simp [trunc_partial, wave_partial]

theorem trunc_heat (m : ℕ) (σ t : ℝ) (x : Cell 2) :
    deriv (fun u => truncation m σ u x) t =
      σ * ∑ j, cellPartial j (cellPartial j (truncation m σ t)) x := by
  have hd (n : ℕ) : HasDerivAt (fun u => weight σ u n * wave n x)
      (σ * (weight σ t n * (-(frequency n)^2 * wave n x))) t := by
    have ht := (((((hasDerivAt_id' t).const_mul (-(frequency n)^2 * σ)).exp).const_mul
      (gain n)).mul_const (wave n x))
    convert ht using 1
    unfold weight
    ring
  have he := (HasDerivAt.fun_sum (u := range m) fun n _ => hd n).const_add 1
  rw [show deriv (fun u => truncation m σ u x) t = _ from he.deriv, Fin.sum_univ_two, flat,
    trunc_partial m σ t 1, partial_sum 1 (fun n => (test n).partial 1)]
  simp only [harmonic]
  simp only [cellPartial, fderiv_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_add,
    mul_sum]

theorem pointwise (m : ℕ) (σ T : ℝ) :
    PointwiseReferenceEquation 0 (shearField singularProfile) 0 (truncation m σ) shearBasis σ T := by
  refine ae_of_all _ fun t => ae_of_all _ fun x => ?_
  rw [trunc_heat]
  simp [Fin.sum_univ_two, flat, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, kernelDiv]

end Checks.Lacunary

end JabinWang
