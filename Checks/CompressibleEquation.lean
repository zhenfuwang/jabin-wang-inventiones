import Checks.CompressibleReference
import Checks.TangentialKernel

/-!
# The two equations for the compressible example

Vertical detailed balance yields the one-site stationary equation.
The same horizontal line interaction acts on the particle system and
on the reference. It is tangent to both stationary profiles.
-/

namespace JabinWang.Checks.Compressible
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {t s : ℝ} {N : ℕ}

theorem stationary {a : Cell 2 → ℝ} {σ : ℝ} {κ : KernelDistribution 2}
    (ha : PeriodicTest a) (hh : cellPartial 0 a = 0)
    (hv : ∀ x, σ * cellPartial 1 a x = vertical x * a x)
    (hd : DivergenceFreeKernel κ) (hk : ∀ φ, κ 1 φ = 0) (t : ℝ) :
    PointwiseReferenceEquation κ field divergence (fun _ => a) shearBasis σ t := by
  refine ae_of_all _ fun u => ae_of_all _ fun x => ?_
  have hc : PeriodicTest (fun _ : Cell 2 => σ) := ⟨contDiff_const, fun _ _ => rfl⟩
  have he := partial_product hc (ha.partial 1) 1 x
  have hzero : cellPartial 1 (fun _ : Cell 2 => σ) x = 0 := by simp [cellPartial]
  rw [funext hv, partial_product vertical_test ha, hzero, zero_mul, zero_add] at he
  have hz : cellPartial 0 (0 : Cell 2 → ℝ) x = 0 := by simp [cellPartial]
  rw [hd _ (ha.reflect x)]
  simp only [Fin.sum_univ_two, hh, hz, Pi.zero_apply, zero_add, mul_zero, hk,
    add_zero, deriv_const, ← he, field, inner_add_left, shearField,
    real_inner_smul_left, orthonormal_iff_ite.mp shearBasis_orthonormal]
  simp [divergence, mul_comm]
  ring

theorem profile_equation (t : ℝ) :
    PointwiseReferenceEquation 0 field divergence (fun _ => profile) shearBasis 1 t :=
  stationary profile_test profile_horizontal (fun x => by rw [one_mul, flux])
    DivergenceFreeKernel.zero (fun _ => rfl) t

theorem reference_equation (t : ℝ) :
    PointwiseReferenceEquation lineKernel field divergence (fun _ => reference) shearBasis (1 / 2) t :=
  stationary reference_test reference_horizontal reference_flux lineKernel_solenoidal
    (fun _ => by simp [lineKernel]) t

noncomputable def particles (N : ℕ) (_ : ℝ) := productDensity N profile

noncomputable def particleGradient (N : ℕ) :=
  (configurationTest shearBasis (productDensity N profile)).grad

theorem moving (N : ℕ) (t : ℝ) : MovingDensity (particles N) t :=
  moving_tensor (profile_smooth t) (by norm_num) N

theorem tangent (N : ℕ) (s : ℝ) : TangentialKernel lineKernel (particles N s) := by
  intro j
  by_cases hj : j = 0
  · subst j
    right
    intro i x
    rw [particles, (product_partials profile_test x i 0).1, profile_horizontal,
      Pi.zero_apply, zero_mul]
  · left
    simp [lineKernel, hj]

theorem interior (N : ℕ) (ht : 0 ≤ t) :
    InteriorEntropySolution (particles N) (particleGradient N) shearBasis field divergence
      lineKernel 1 t := by
  have h := moving N t
  exact add_tangential_kernel lineKernel_solenoidal lineKernel_mem shearBasis_orthonormal
    (fun s => h.density ht s) (tangent N)
    (h.interior ht shearBasis_orthonormal bounded
      (tensor_equation (profile_smooth t) (profile_equation t) N))

theorem compact (N : ℕ) (ht : 0 < t) :
    CompactEntropySolution (particles N) (particleGradient N) shearBasis field divergence
      lineKernel 1 t :=
  ((interior N ht.le).weak ht.le).compact ht zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem bounded.measurable

end JabinWang.Checks.Compressible
