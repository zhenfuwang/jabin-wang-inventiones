import JabinWang.TestGradient
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth majorants of absolute values with controlled variation
-/

namespace JabinWang
open MeasureTheory Filter Set Real Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {u k φ : Cell d → ℝ} {δ B C : ℝ}

/-- The regularization used below commutes with translations. -/
noncomputable def smoothMagnitude (δ x : ℝ) := √(x^2 + δ^2)

theorem smoothMagnitude_pos (hδ : 0 < δ) (x : ℝ) : 0 < smoothMagnitude δ x :=
  sqrt_pos.mpr (by positivity)

theorem abs_le_smoothMagnitude (δ x : ℝ) : |x| ≤ smoothMagnitude δ x :=
  abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem smoothMagnitude_le (hδ : 0 ≤ δ) (x : ℝ) : smoothMagnitude δ x ≤ |x| + δ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_abs]
  linarith [mul_nonneg (abs_nonneg x) hδ]

theorem smoothMagnitude_deriv (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothMagnitude δ) (x / smoothMagnitude δ x) x := by
  have ha := (((hasDerivAt_id' x).pow 2).add_const (δ^2)).sqrt (by simp; positivity)
  convert ha using 1
  simp [smoothMagnitude]
  ring

theorem smoothMagnitude_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (smoothMagnitude δ) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun x => by simp; positivity

theorem PeriodicTest.magnitude (h : PeriodicTest φ) (hδ : 0 < δ) :
    PeriodicTest (fun x => smoothMagnitude δ (φ x)) :=
  ⟨(smoothMagnitude_smooth hδ).comp h.1, fun b x => congrArg _ (h.2 b x)⟩

theorem PeriodicTest.magnitude_partial (h : PeriodicTest φ) (hδ : 0 < δ)
    (j : Fin d) (x : Cell d) :
    cellPartial j (fun y => smoothMagnitude δ (φ y)) x =
      φ x / smoothMagnitude δ (φ x) * cellPartial j φ x := by
  have he := (smoothMagnitude_deriv hδ (φ x)).comp_hasFDerivAt x
    (h.1.differentiable (by simp) x).hasFDerivAt
  unfold cellPartial
  rw [show fderiv ℝ (fun y => smoothMagnitude δ (φ y)) x = _ from he.fderiv]
  rfl

theorem PeriodicTest.magnitude_variation (h : PeriodicTest φ) (hδ : 0 < δ) :
    testVariation (fun y => smoothMagnitude δ (φ y)) ≤ testVariation φ := by
  refine sum_le_sum fun j _ => integral_mono ((h.magnitude hδ).partial j).integrable.norm
    (h.partial j).integrable.norm (fun x => ?_)
  rw [h.magnitude_partial hδ,norm_mul,Real.norm_eq_abs,abs_div,
    abs_of_pos (smoothMagnitude_pos hδ _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (smoothMagnitude_pos hδ _)).mpr (abs_le_smoothMagnitude _ _))

theorem PeriodicTest.magnitude_mass (h : PeriodicTest φ) (hδ : 0 < δ) :
    (∫ y, smoothMagnitude δ (φ y) ∂torusVolume d) ≤
      (∫ y, |φ y| ∂torusVolume d) + δ := by
  refine (integral_mono (h.magnitude hδ).integrable
    (h.integrable.abs.add (integrable_const δ)) (fun x => smoothMagnitude_le hδ.le (φ x))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h.integrable.abs (integrable_const δ)]
  simp

end JabinWang
