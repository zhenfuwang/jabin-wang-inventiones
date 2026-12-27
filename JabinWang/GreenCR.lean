import JabinWang.GreenCorrection

/-!
# Divergence and curl of the regular correction from the Cauchy–Riemann equations
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}

private theorem coord_fderiv (x v : Cell 2) : fderiv ℝ coord x v = coord v := by
  have hf := (ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x)).add
    ((ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x)).mul_const I)
  rw [show fderiv ℝ coord x = _ from hf.fderiv]
  change (v 0 : ℂ) + I * (v 1 : ℂ) = _
  rw [mul_comm I]
  rfl

private theorem correction_partial (α : ℝ) (i j : Fin 2) (hx : x ∈ square) :
    cellPartial j (correction α i) x =
      α * component i (coord (Pi.single j 1) * deriv regular (coord x) +
        2 * π * I * ((Pi.single j 1 : Cell 2) 1 : ℂ)) := by
  have hr := ((analyticAt_regular (near_square hx)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp x (coord_smooth.differentiable (by simp) x).hasFDerivAt
  have hb := (ofRealCLM.hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x)).const_mul (2 * (π : ℂ) * I)
  have he := ((component i).hasFDerivAt.comp x (hr.add hb)).const_mul α
  have heq : localPart α i = fun w : Cell 2 => α * component i
      (regular (coord w) + 2 * (π : ℂ) * I * (w 1 : ℂ)) := by
    funext w
    rw [localPart, background, coord_im]
  rw [cellPartial, (correction_local α i hx).fderiv_eq, heq]
  erw [he.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, coord_fderiv]
  rfl

theorem correction_div (α : ℝ) (hx : x ∈ square) :
    ∑ i, cellPartial i (correction α i) x = 0 := by
  rw [Fin.sum_univ_two, correction_partial α _ _ hx, correction_partial α _ _ hx]
  simp [coord, mul_re, mul_im]

/-- The Cauchy–Riemann equations leave only the constant background vorticity. -/
theorem correction_curl (α : ℝ) (hx : x ∈ square) :
    cellPartial 0 (correction α 1) x - cellPartial 1 (correction α 0) x = -(2 * π * α) := by
  rw [correction_partial α _ _ hx, correction_partial α _ _ hx]
  simp [coord, mul_re, mul_im]
  ring

theorem isCorrection (α : ℝ) : Correction (correction α) where
  regular i := (correction_smooth α i).of_le (by simp)
  normal := correction_normal α
  divergence _ hx := correction_div α hx
  mean := correction_mean α

theorem kernel_divergence (α : ℝ) : DivergenceFreeKernel (functionKernel (kernel α)) :=
  (isCorrection α).biot_divergence α

end

end SquareGreen

end JabinWang
