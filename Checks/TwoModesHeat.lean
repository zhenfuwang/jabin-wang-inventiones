import Checks.TwoModesDensity
import Checks.LineKernel
import JabinWang.InviscidSmoothSlab

/-!
# Reference equation for the two modes in the presence of singular drifts
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem heat (a t : ℝ) (x : Cell 2) :
    deriv (fun u => profile a u x) t =
      ∑ j, cellPartial j (cellPartial j (profile a t)) x := by
  have hd (n : ℕ) : HasDerivAt (fun u => coeff a u n * wave n x)
      (coeff a t n * (-(frequency n)^2 * wave n x)) t := by
    have ht := ((((((hasDerivAt_id' t).const_mul (-(frequency n)^2 * 1)).exp).const_mul
      (gain n)).const_mul (if n = 0 then (1:ℝ) else a)).mul_const (wave n x))
    convert ht using 1
    unfold coeff weight
    ring
  have he := (HasDerivAt.fun_sum (u := Finset.range 2) fun n _ => hd n).const_add 1
  rw [show deriv (fun u => profile a u x) t = _ from he.deriv, Fin.sum_univ_two, horizontal,
    coeff_partial a t 1, partial_sum 1 (fun n => (test n).partial 1)]
  simp only [harmonic]
  simp only [cellPartial, fderiv_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_add]

theorem shear_equation (a T : ℝ) :
    PointwiseReferenceEquation 0 (shearField singularProfile) 0 (profile a) shearBasis 1 T := by
  refine ae_of_all _ fun t => ae_of_all _ fun x => ?_
  rw [heat]
  simp [Fin.sum_univ_two, horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, kernelDiv]

theorem line_equation (T : ℝ) :
    PointwiseReferenceEquation lineKernel (shearField singularProfile) 0 reference shearBasis 1 T := by
  refine ae_of_all _ fun t => ae_of_all _ fun x => ?_
  have hd := lineKernel_solenoidal _ ((profile_test le_rfl zero_le_one t).reflect x)
  unfold reference
  rw [heat, hd]
  simp [Fin.sum_univ_two, horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, lineKernel]

theorem flux (hT : 0 < T) :
    CompactFluxEquation lineKernel (shearField singularProfile) reference shearBasis 1 T :=
  (smooth le_rfl zero_le_one T).compactFlux hT lineKernel_mem lineKernel_solenoidal.div_mem
    shearBasis_orthonormal (singularShear_current 1).1 (line_equation T)

theorem regularity (hT : 0 ≤ T) :
    ∃ B, Inviscid.W1Reference reference T (1/2) B B := by
  have hs := smooth le_rfl zero_le_one T
  obtain ⟨B,hr⟩ := hs.w1Reference hT (by norm_num)
  exact ⟨B, hr.measurable, hr.periodic, hr.initial,
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ae_of_all _ fun x => hs.lower t ht x,
    hr.spatial, hr.density_nonneg, hr.gradient_nonneg⟩

end JabinWang.Checks.TwoModes
