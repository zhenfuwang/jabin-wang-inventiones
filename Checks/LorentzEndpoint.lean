import JabinWang.InverseDistance
import JabinWang.CoordinatePrimitive
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The one-dimensional endpoint of Proposition 2

The periodic reciprocal is weak L¹ on the circle yet fails even to
be integrable. Thus the tail bound by itself no longer gives the
locally integrable density needed to take a mean.
-/

namespace JabinWang.Checks.LorentzEndpoint
open MeasureTheory Set Real

noncomputable def reciprocal (x : Cell 1) := (Int.fract (x 0))⁻¹

theorem periodic (b : Fin 1 → ℤ) :
    Function.Periodic reciprocal (fun j => (b j : ℝ)) := by
  intro x
  simp [reciprocal, Int.fract_add_intCast]

theorem weak_one : LorentzBound (torusVolume 1) 1 reciprocal 2 := by
  rw [show (2 : ℝ) = 2 * 1 by ring]
  apply LorentzBound.of_inverseDistance zero_lt_one ((measurable_pi_apply 0).fract.inv)
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin 1 =>
    (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
  have h : ‖torusPoint x‖ ≤ |x 0| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change ‖(x 0 : AddCircle (1 : ℝ))‖ ≤ |x 0|
    rcases le_total |x 0| (|(1 : ℝ)| / 2) with ht | ht
    · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ht).le
    exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans ht
  change |reciprocal x| * ‖torusPoint x‖ ≤ 1
  rw [reciprocal, Int.fract_eq_self.mpr (hx 0 trivial), abs_inv]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  by_cases hz : x 0 = 0
  · simp [hz]
  exact (inv_mul_cancel₀ (abs_ne_zero.mpr hz)).le

theorem not_integrable : ¬ Integrable reciprocal (torusVolume 1) := by
  intro h
  have hi := ((torus_projection (0 : Fin 1)).integrable_comp
    (g := fun x : ℝ => (Int.fract x)⁻¹)
    measurable_id.fract.inv.aestronglyMeasurable).mp h
  have hr : IntegrableOn (fun x : ℝ => x⁻¹) (Ico 0 1) := hi.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    simp only [Int.fract_eq_self.mpr hx])
  rw [IntegrableOn, restrict_Ico_eq_restrict_Ioc] at hr
  have ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hr
  rw [intervalIntegrable_inv_iff, uIcc_of_le zero_le_one] at ht
  norm_num at ht

end JabinWang.Checks.LorentzEndpoint
