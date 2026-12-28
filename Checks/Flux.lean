import JabinWang.UniformReference
import Checks.Drift.Shear

/-!
# Uniform stationary solutions in the torus flux formulation

A negative Sobolev kernel annihilates constants. Thus it need not have
zero divergence for the uniform density to remain stationary under a
divergence-free external field. The second check uses a singular shear
with no finite second moment.
-/

namespace JabinWang.Checks
open MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace

variable {d : ℕ} {κ : KernelDistribution d}

/-- Smoothing the constant density preserves it at each scale, and the
negative Sobolev bound forces the resulting kernel action to vanish. -/
theorem kernelConvolution_uniform (hκ : NegSobolev κ) (i : Fin d) (x : Cell d) :
    kernelConvolution κ i (fun _ => 1) x = 0 :=
  UniformReference.kernel_zero hκ i x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {e : Fin d → E}

/-- The uniform stationary density solves the flux equation for any
diffusion coefficient and every admissible interaction kernel. -/
theorem uniform_torusFlux (hκ : NegSobolev κ) (hF : BoundedDivergence F 0 e) (σ t : ℝ) :
    TorusFluxEquation κ F (fun _ _ => 1) e σ t :=
  UniformReference.flux hκ hF σ t

/-- The inverse-square-root shear is permitted despite its failure of L². -/
theorem singularShear_torusFlux {κ : KernelDistribution 2} (hκ : NegSobolev κ) (σ t : ℝ) :
    TorusFluxEquation κ (shearField singularProfile) (fun _ _ => 1) shearBasis σ t ∧
      ¬ MemLp (shearField singularProfile) 2 (torusVolume 2) :=
  ⟨uniform_torusFlux hκ (singularShear_current 1).1 σ t,
    shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp⟩

end JabinWang.Checks
