import Checks.MovingEquation

/-!
# The logarithmic test of the strong particle equation

The derivative of entropy gives the full Fisher coefficient. The
remaining term is the pairing with the true external divergence.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}

namespace StationaryDensity
variable {p : (Fin N → Cell d) → ℝ}

theorem log_test (h : StationaryDensity p) : JointPeriodicTest (fun x => 1 + Real.log (p x)) :=
  joint_of_periodic (contDiff_const.add (h.test.1.log (fun x => (h.positive x).ne')))
    (fun a x => by rw [h.test.2.1 a x])

theorem log_partial (h : StationaryDensity p) (i : Fin N) (j : Fin d) (x : Fin N → Cell d) :
    jointPartial i j (fun y => 1 + Real.log (p y)) x = jointPartial i j p x / p x := by
  rw [jointPartial, fderiv_const_add, fderiv.log (h.test.1.differentiable (by simp) x)
    (h.positive x).ne', ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

theorem log_drift (h : StationaryDensity p) (hF : BoundedDivergence F f e) :
    (∫ x, p x * jointAdvection F e (fun y => 1 + Real.log (p y)) x ∂jointVolume N d) =
      -(∫ x, jointDiv f x * p x ∂jointVolume N d) := by
  refine Eq.trans ?_ (joint_field_parts hF h.test)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [jointAdvection, mul_sum, h.log_partial]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp [(h.positive x).ne']

theorem log_diffusion (h : StationaryDensity p) (he : Orthonormal ℝ e) (s : ℝ) :
    (∫ x, jointLaplacian p x * (1 + Real.log (p x)) ∂jointVolume N d) =
      -(∑ i, ∫ x, ‖(configurationTest e p).grad i (s, x)‖ ^ 2 / p x ∂jointVolume N d) := by
  rw [joint_laplacian_parts h.test h.log_test]
  refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :=
    joint_integrable (joint_product (partial_joint h.test i j) (partial_joint h.log_test i j))
  rw [← integral_finset_sum _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he' : (configurationTest e p).grad i (s, x) = ∑ j, jointPartial i j p x • e j := rfl
  dsimp only
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 2 [he']
  simp only [inner_sum, real_inner_smul_right, configuration_coordinate he, h.log_partial,
    sum_div, mul_div_assoc]

end StationaryDensity

namespace MovingDensity
variable {p : ℝ → (Fin N → Cell d) → ℝ} {t s σ : ℝ}

theorem tested_log (h : MovingDensity p t) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (heq : StrongParticleSlice p F f e σ s)
    (hs : s ∈ Icc 0 t) :
    (∫ x, deriv (fun q => p q x) s * (1 + Real.log (law p t s x)) ∂jointVolume N d) =
      -(∫ x, jointDiv f x * law p t s x ∂jointVolume N d) -
        σ * ∑ i, ∫ x, ‖gradient p e t i (s, x)‖ ^ 2 / law p t s x ∂jointVolume N d := by
  have hp := h.slice s hs
  simp only [gradient, law_eq p hs]
  rw [h.tested hF heq hs hp.log_test, hp.log_drift hF, hp.log_diffusion he s]
  ring

end MovingDensity
end JabinWang.Checks
