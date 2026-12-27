import JabinWang.Lemma5Real
import JabinWang.InviscidPeriodicLipschitz
import Checks.CornerDensity

/-!
# Lemma 5 at a nonintegral exponent below d+1

The density has a corner at the origin. The estimate for the supplied
continuous version holds simultaneously against every second point,
including at the corner and across the faces of the periodic cell.
-/

namespace JabinWang.Checks.Corner
open MeasureTheory Morrey Inviscid Metric
open scoped ENNReal

noncomputable def G := weakGradientSize (fun j => cellPartial j profile)

theorem power_bound (x : Cell 2) : |G x| ^ (5/2 : ℝ) ≤ (2 : ℝ) ^ (5/2 : ℝ) := by
  have hu (j) := lipschitz_partial_bound lipschitz j x
  have h : 0 ≤ G x := by
    unfold G weakGradientSize
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg h]
  apply Real.rpow_le_rpow h _ (by norm_num)
  simpa [G,weakGradientSize] using Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j

theorem maximal_bound (x : Cell 2) :
    maxPower (5/2) G x ≤ ENNReal.ofReal ((2 : ℝ) ^ (5/2 : ℝ)) := by
  apply iSup₂_le
  intro r hr
  apply ENNReal.ofReal_le_ofReal
  rw [centeredAverage]
  have hv : 0 < volume.real (closedBall x r) := by rw [centered_volume x hr.le]; positivity
  rw [div_le_iff₀ hv, mul_comm]
  have hb : IntegrableOn (fun _ => (2 : ℝ) ^ (5/2 : ℝ)) (closedBall x r) volume :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hb
    (ae_of_all _ fun y => ?_)).trans_eq ?_
  · dsimp only
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (G y)) _)]
    exact power_bound y
  rw [setIntegral_const, smul_eq_mul]

theorem estimate_all :
    (¬ DifferentiableAt ℝ profile 0) ∧ ∀ x y, |profile x - profile y| ≤
      morreyConstant 2 (5/2) * ‖torusPoint (x-y)‖ * (maxPower (5/2) G x).toReal ^ (5/2 : ℝ)⁻¹ := by
  have h : CellLipschitz profile := ⟨periodic,_,lipschitz⟩
  have hi (j : Fin 2) : MemLp (cellPartial j profile) (ENNReal.ofReal (5/2)) (torusVolume 2) :=
    (memLp_top_of_bound (measurable_fderiv_apply_const ℝ profile
      (Pi.single j 1)).aestronglyMeasurable (1 : ℝ)
      (ae_of_all _ (lipschitz_partial_bound lipschitz j))).mono_exponent le_top
  have hf := h.w11.field_at (by norm_num : (1:ℝ) ≤ 5/2) (by norm_num)
    (gradient_power_integrable (by norm_num) hi)
  refine ⟨corner, fun x y => ?_⟩
  have he := hf.centered periodic ((maximal_bound x).trans_lt ENNReal.ofReal_lt_top).ne y
  rw [Measure.eq_of_ae_eq hf.agree hf.continuous lipschitz.continuous] at he
  exact he

end JabinWang.Checks.Corner
