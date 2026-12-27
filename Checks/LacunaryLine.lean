import Checks.LacunaryDensity
import Checks.LineSingular
import Checks.Drift.Shear
import JabinWang.CellShift

/-!
# The line distribution acting on a vertical Fourier series
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


theorem vertical {x y : Cell 2} (h : x 1 = y 1) (σ t : ℝ) :
    density σ t x = density σ t y := by
  simp only [density, mode, wave, h]

/-- The mollified convolution sees the trace on the line. -/
theorem line_value (hσ : 0 ≤ σ) (t : ℝ) (x : Cell 2) :
    kernelConvolution lineKernel 0 (density σ t) x = density σ t x - 1 := by
  have hc : Continuous (density σ t) :=
    (continuous hσ).comp (f := fun x : Cell 2 => (t,x)) (continuous_const.prodMk continuous_id)
  have hb (y) := (limits hσ t y).2
  let L := fun y : ℝ => x - MeasurableEquiv.finTwoArrow.symm (y, (0:ℝ))
  have hl : Continuous L := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [L] <;> fun_prop
  have ha := (smoothSeq_trace (μ := volume) (ν := volume.restrict (Ico 0 1)) hl hc hb).integral
  have hd := (smoothSeq_trace (μ := volume) (ν := torusVolume 2)
    (ι := fun y => x - y) (continuous_const.sub continuous_id) hc hb).integral
  have he (a : ℝ) : density σ t (L a) = density σ t x := vertical (by simp [L]) σ t
  have hu := ha.sub hd
  simp only [Function.comp_apply, he, integral_cell_sub (periodic σ t) x, mass hσ] at hu
  unfold kernelConvolution
  apply Tendsto.limUnder_eq
  simpa [lineKernel, L] using hu

theorem velocity (hσ : 0 ≤ σ) (t : ℝ) (x : Cell 2) (j : Fin 2) :
    torusVelocity lineKernel (shearField singularProfile) (density σ) shearBasis t j x =
      if j = 0 then singularProfile (x 1) + (density σ t x - 1) else 0 := by
  have hz : kernelConvolution lineKernel 1 (density σ t) x = 0 := by
    unfold kernelConvolution
    apply Tendsto.limUnder_eq
    simp [lineKernel]
  fin_cases j <;> simp [torusVelocity, Fin.sum_univ_two, line_value hσ, hz, shearField,
    inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp shearBasis_orthonormal]

end Checks.Lacunary

end JabinWang
