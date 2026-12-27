import Checks.LabelMode

/-!
# The relative Fourier mode as a particle Laplacian eigenfunction
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

variable (a : Fin 2 ↪ Fin N)

noncomputable def phase (x : Fin N → Cell 2) : ℝ := (x (a 0) 1 - x (a 1) 1) * (2 * π)

theorem phase_derivative (x : Fin N → Cell 2) :
    HasFDerivAt (phase a) (fderiv ℝ (phase a) 0) x := by
  have h (y : Fin N → Cell 2) :=
    ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (y (a 0))).comp y
        (hasFDerivAt_apply (𝕜 := ℝ) (a 0) y)).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (y (a 1))).comp y
        (hasFDerivAt_apply (𝕜 := ℝ) (a 1) y))).mul_const (2 * π))
  rw [show fderiv ℝ (phase a) 0 = _ from (h 0).fderiv]
  exact h x

theorem phase_apply (y : Fin N → Cell 2) : fderiv ℝ (phase a) 0 y = phase a y := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Cell 2)).comp
      (0 : Fin N → Cell 2) (hasFDerivAt_apply (𝕜 := ℝ) (a 0) 0)).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Cell 2)).comp
      (0 : Fin N → Cell 2) (hasFDerivAt_apply (𝕜 := ℝ) (a 1) 0))).mul_const (2 * π))
  rw [show fderiv ℝ (phase a) 0 = _ from h.fderiv]
  exact mul_comm (2 * π) (y (a 0) 1 - y (a 1) 1)

theorem mode_partial (i : Fin N) (j : Fin 2) :
    jointPartial i j (mode a) = fun x =>
      -sin (phase a x) * phase a (Pi.single i (Pi.single j 1)) := by
  funext x
  have hd := (phase_derivative a x).cos
  rw [jointPartial,show fderiv ℝ (mode a) x = _ from hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,phase_apply]

theorem horizontal (i : Fin N) : jointPartial i 0 (mode a) = 0 := by
  rw [mode_partial]
  funext x
  simp [phase,Pi.single_apply]
  split_ifs <;> simp

theorem vertical (i : Fin N) (x : Fin N → Cell 2) :
    jointPartial i 1 (jointPartial i 1 (mode a)) x =
      (if a 0 = i then -(2 * π)^2 * mode a x else 0) +
      (if a 1 = i then -(2 * π)^2 * mode a x else 0) := by
  let y : Fin N → Cell 2 := Pi.single i (Pi.single 1 1)
  have hd := ((phase_derivative a x).sin.neg).mul_const (phase a y)
  rw [mode_partial,jointPartial,
    show fderiv ℝ (fun z => -sin (phase a z) * phase a y) x = _ from hd.fderiv]
  change phase a y * -(cos (phase a x) * fderiv ℝ (phase a) 0 y) = _
  rw [phase_apply]
  change phase a y * -(mode a x * phase a y) = _
  have hne := a.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  simp only [phase,y,Pi.single_apply]
  split_ifs with hi hj hk
  · exact (hne (hi.trans hj.symm)).elim
  all_goals norm_num <;> ring

theorem laplacian (x : Fin N → Cell 2) :
    jointLaplacian (mode a) x = -(8 * π ^ 2) * mode a x := by
  change (∑ i, ∑ j, jointPartial i j (jointPartial i j (mode a)) x) = _
  simp only [Fin.sum_univ_two,horizontal,vertical]
  have hz (i : Fin N) : jointPartial i 0 (0 : (Fin N → Cell 2) → ℝ) x = 0 := by
    simp [jointPartial]
  simp [hz,Finset.sum_add_distrib]
  ring

end Checks.Labels

end JabinWang
