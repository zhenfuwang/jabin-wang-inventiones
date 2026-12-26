import Checks.FirstOrder
import JabinWang.Theorem1Compact

/-!
# The single-test formulation of Theorem 1

The field is the shear with infinite second moment. First recover
the equation with one space-time integral from the previously tested
uniform solution. The main result then takes this equation as input.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

theorem compact_shear {N : ℕ} {t σ : ℝ} (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    CompactFluxEquation 0 F r shearBasis σ t ∧
      EntropySolution p shearBasis F 0 0 σ t ∧
      Theorem1 p r shearBasis F 0 0 t σ σ 1 ∧
      ∀ s ∈ Icc 0 t, particleKL (torusVolume 2) (p s) (r s) ≤ 1 / N := by
  intro F p r
  have hk : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  have hr := uniform_reference 2 t
  have hF := (singularShear_current N).1
  have heq := (compactFlux_iff_spaceTime ht (hr.data (referenceExponent_mem 2)).1 hk hd
    shearBasis_orthonormal hF).mpr ((singularShear_torusFlux hk σ t).1.interior.spaceTime ht le_rfl
      hr (referenceExponent_mem 2) hk hd shearBasis_orthonormal hF)
  have hsol : EntropySolution p shearBasis F 0 0 σ t := ⟨0,
    ((singularShear_solution N ht.le σ).interior.weak ht.le).compact ht hσ
      (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd hF.measurable⟩
  have h := theorem1_compact hN ht hσ le_rfl zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    hk hd hF hr heq hsol
  refine ⟨heq, hsol, h, ?_⟩
  have hu := h.continuous ht continuousOn_const (fun _ _ => by dsimp only [p]; exact continuousOn_const)
  intro s hs
  refine (hu s hs).trans_eq ?_
  simp [FirstOrder.extendedUpper, (zero_kernel_split (d := 2)).1, particleKL, densityKL,
    productDensity, p]

end JabinWang.Checks
