import Checks.VortexWave
import JabinWang.InviscidPeriodicLipschitz

/-!
# A positive probability density with a weak log Hessian

The normalized exponential is constant along horizontal lines. Its
vertical score has a corner, which rules out a classical C² profile.
-/

namespace JabinWang.Checks.VortexWave
open MeasureTheory Real Inviscid

noncomputable def Z := ∫ x, exp (potential x) ∂torusVolume 2
noncomputable def profile (x : Cell 2) := exp (potential x) / Z

theorem Z_pos : 0 < Z := by
  have h := potential_c1.exp.continuous
  obtain ⟨B,hb⟩ := periodic_bound h (fun b x => congrArg exp (potential_periodic b x))
  exact integral_exp_pos (Integrable.of_bound h.aestronglyMeasurable B (ae_of_all _ hb))

theorem positive (x : Cell 2) : 0 < profile x := div_pos (exp_pos _) Z_pos

theorem mass : (∫ x, profile x ∂torusVolume 2) = 1 := by
  unfold profile
  rw [integral_div, show (∫ x, exp (potential x) ∂torusVolume 2) = Z from rfl, div_self Z_pos.ne']

theorem periodic (b : Fin 2 → ℤ) : Function.Periodic profile (fun j => (b j : ℝ)) :=
  fun x => congrArg (fun t => exp t / Z) (potential_periodic b x)

theorem profile_c1 : ContDiff ℝ 1 profile := potential_c1.exp.div_const _

theorem lip : CellLipschitz profile := .of_c1 profile_c1 periodic

theorem horizontal (x : Cell 2) : cellPartial 0 profile x = 0 := by
  have hd := ((potential_c1.differentiable le_rfl x).hasFDerivAt.exp).mul_const Z⁻¹
  rw [cellPartial, show profile = fun y => exp (potential y) * Z⁻¹ from
    funext fun y => div_eq_mul_inv _ _, hd.fderiv]
  have he := (partials x).1
  unfold cellPartial at he
  simp [he]

theorem log_eq : (fun x => log (profile x)) = fun x => potential x - log Z := by
  funext x
  rw [profile, log_div (exp_pos _).ne' Z_pos.ne', log_exp]

theorem log_lip : CellLipschitz (fun x => log (profile x)) := by
  apply CellLipschitz.of_c1
  · rw [log_eq]
    exact potential_c1.sub contDiff_const
  exact fun b x => congrArg log (periodic b x)

theorem log_partial (j) :
    cellPartial j (fun x => log (profile x)) = cellPartial j potential := by
  rw [log_eq]
  funext x
  have hd := (potential_c1.differentiable le_rfl x).hasFDerivAt.sub_const (log Z)
  rw [cellPartial, hd.fderiv]
  rfl

theorem log_corner : ¬ DifferentiableAt ℝ (cellPartial 1 (fun x => log (profile x))) 0 := by
  rw [log_partial]
  exact corner

theorem score_lip (j) : CellLipschitz (cellPartial j (fun x => log (profile x))) := by
  rw [log_partial]
  fin_cases j
  · change CellLipschitz (cellPartial 0 potential)
    rw [show cellPartial 0 potential = fun _ => 0 from funext fun x => (partials x).1]
    exact .of_c1 contDiff_const (fun _ _ => rfl)
  change CellLipschitz (cellPartial 1 potential)
  rw [show cellPartial 1 potential = fun x => |wave x| * factor x from funext fun x => (partials x).2]
  exact (CellLipschitz.of_c1 wave_c1 wave_periodic).abs.mul
    (.of_c1 (by unfold factor; fun_prop) factor_periodic)

theorem hessian : ∃ M, 0 ≤ M ∧ LogHessianSlice profile M :=
  log_lip.hessian score_lip (fun x => (positive x).le) mass

theorem reference (t : ℝ) : ∃ B, W1Reference (fun _ => profile) t 0 B B := by
  obtain ⟨B,hB,hb⟩ := lip.slice
  exact ⟨B, (profile_c1.continuous.comp continuous_snd).measurable, periodic, mass,
    ae_of_all _ fun _ => ae_of_all _ fun x => (positive x).le, ae_of_all _ fun _ => hb, hB, hB⟩

end JabinWang.Checks.VortexWave
