import JabinWang.GreenTest
import JabinWang.GreenCR

/-!
# Coordinate fluxes for the curl on nonsingular sections
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}

/-- The vector (K₂, −K₁) has divergence equal to the curl of K. -/
def flux (α : ℝ) (j : Fin 2) (x : Cell 2) :=
  α * (x j / squareRadius x) + rotation (other j) * correction α (other j) x

def fluxDeriv (α : ℝ) (j : Fin 2) (x : Cell 2) :=
  α * diag j x + rotation (other j) * cellPartial j (correction α (other j)) x

theorem flux_field (α : ℝ) (j : Fin 2) (x : Cell 2) :
    flux α j x = rotation (other j) * field α (other j) x := by
  rw [flux, field, singular_eq, other_other]
  fin_cases j <;> simp [other, rotation, add_comm]

theorem flux_kernel (α : ℝ) (j : Fin 2) (x : Cell 2) :
    Vortex.lift (flux α j) x = rotation (other j) * kernel α (other j) x := by
  rw [kernel_lift]
  exact flux_field _ _ _

theorem flux_integrable (α : ℝ) (j : Fin 2) :
    Integrable (Vortex.lift (flux α j)) (torusVolume 2) :=
  ((radial_lines j).integrable.const_mul α).add
    ((lift_integrable (correction_smooth α (other j)).continuous).const_mul _)

theorem fluxDeriv_add (α : ℝ) (hx : x ∈ square) :
    fluxDeriv α 0 x + fluxDeriv α 1 x = -(2 * π * α) := by
  simp only [fluxDeriv, show other 0 = 1 from rfl, show other 1 = 0 from rfl,
    show rotation 1 = 1 by simp [rotation], show rotation 0 = -1 from rfl]
  linear_combination α * diag_add x + correction_curl α hx

theorem point_mem (j : Fin 2) {y : Cell 1} (hy : y 0 ∈ Icc (-(1/2)) (1/2))
    (hs : s ∈ Icc (-(1/2)) (1/2)) : point j y s ∈ square := by
  constructor <;> intro i <;> fin_cases j <;> fin_cases i <;>
    first | exact hy.1 | exact hy.2 | exact hs.1 | exact hs.2

theorem flux_faces (α : ℝ) (j : Fin 2) {y : Cell 1} (hy : y 0 ∈ Icc (-(1/2)) (1/2)) :
    flux α j (point j y (-(1/2))) = flux α j (point j y (1/2)) := by
  rw [flux_field, flux_field, field_eq α _ (point_mem _ hy (left_mem_Icc.mpr (by norm_num))),
    field_eq α _ (point_mem _ hy (right_mem_Icc.mpr (by norm_num))), profile_faces]

theorem point_deriv (j : Fin 2) (y : Cell 1) (s : ℝ) :
    HasDerivAt (point j y) (Pi.single j 1) s := by
  have he : point j y = fun t : ℝ => point j y 0 + t • (Pi.single j 1 : Cell 2) := by
    funext t i
    by_cases h : i = j
    · subst i; simp
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
    simp [point, Fin.succAbove_ne]
  rw [he]
  simpa only [one_smul] using
    ((hasDerivAt_id' s).smul_const (Pi.single j 1 : Cell 2)).const_add (point j y 0)

theorem hasDeriv_point (j : Fin 2) (y : Cell 1) {f : Cell 2 → ℝ}
    (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (fun t => f (point j y t)) (cellPartial j f (point j y s)) s :=
  (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (point_deriv j y s)

theorem hasDeriv_flux (α : ℝ) (j : Fin 2) {y : Cell 1} (hy : y 0 ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => flux α j (point j y t)) (fluxDeriv α j (point j y s)) s := by
  have h : s ^ 2 + y 0 ^ 2 ≠ 0 := by positivity
  have hd := ((hasDerivAt_id' s).div (((hasDerivAt_id' s).fun_pow 2).add_const (y 0 ^ 2)) h)
  have hc := hasDeriv_point j y ((isCorrection α).regular (other j)) s
  simp only [flux, fluxDeriv, diag, point_axis, point_square]
  convert (hd.const_mul α).add (hc.const_mul (rotation (other j))) using 1
  ring

theorem flux_continuous (α : ℝ) (j : Fin 2) {y : Cell 1} (hy : y 0 ≠ 0) :
    Continuous (fun t => fluxDeriv α j (point j y t)) := by
  have h : ∀ t : ℝ, (t ^ 2 + y 0 ^ 2) ^ 2 ≠ 0 := fun _ => by positivity
  have hp := continuous_iff_continuousAt.mpr fun s => (point_deriv j y s).continuousAt
  simp only [fluxDeriv, diag, point_axis, point_square]
  exact (continuous_const.mul ((by fun_prop : Continuous
    (fun s : ℝ => s ^ 2 + y 0 ^ 2 - 2 * s ^ 2)).div (by fun_prop) h)).add
    (continuous_const.mul ((lift_partial_continuous ((isCorrection α).regular _) _).comp hp))

end

end SquareGreen

end JabinWang
