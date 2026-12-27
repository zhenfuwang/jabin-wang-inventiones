import JabinWang.GreenCorrection

/-!
# Integrability of the singular derivative against a test vanishing at the pole
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}


variable {φ : Cell 2 → ℝ}

/-- A periodic test does not detect the choice of the centered representative. -/
theorem lift_test (hφ : PeriodicTest φ) : Vortex.lift φ = φ := by
  funext x
  have he : displacement x = x + fun i => ((-⌊x i + 1/2⌋ : ℤ) : ℝ) := by
    funext i
    simp [displacement, centered_sub, sub_eq_add_neg]
  exact (congrArg φ he).trans (hφ.2 _ x)

/-- The diagonal derivative of the radial part away from the origin. -/
def diag (j : Fin 2) (x : Cell 2) :=
  (squareRadius x - 2 * x j ^ 2) / squareRadius x ^ 2

theorem diag_add (x : Cell 2) : diag 0 x + diag 1 x = 0 := by
  rw [diag, diag, ← add_div, squareRadius]
  ring

theorem diag_bound (j : Fin 2) (x : Cell 2) : |diag j x| ≤ 1 / squareRadius x := by
  have hl := radius_nonneg x
  have ha : |squareRadius x - 2 * x j ^ 2| ≤ squareRadius x := by
    rw [radius_split j, abs_le]
    constructor <;> nlinarith [sq_nonneg (x j), sq_nonneg (x (other j))]
  rw [diag, abs_div, abs_of_nonneg (sq_nonneg (squareRadius x))]
  refine (div_le_div_of_nonneg_right ha (sq_nonneg _)).trans ?_
  by_cases h : squareRadius x = 0
  · simp [h]
  exact le_of_eq (by field_simp)

theorem test_bound (hφ : PeriodicTest φ) (h0 : φ 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ square, |φ x| ≤ C * (|x 0| + |x 1|) := by
  obtain ⟨C,hC⟩ := (show IsCompact square from isCompact_Icc).exists_bound_of_continuousOn
    (hφ.1.continuous_fderiv (by simp)).continuousOn
  have hz : (0 : Cell 2) ∈ square := ⟨fun i => by norm_num, fun i => by norm_num⟩
  have hc := (norm_nonneg _).trans (hC 0 hz)
  refine ⟨C, hc, fun x hx => ?_⟩
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hφ.1.differentiable (by simp) y) hC (convex_Icc _ _) hz hx
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i <;> simp [Real.norm_eq_abs]

/-- The test supplies one power of the distance, leaving the integrable
inverse-radius singularity. This argument controls each partial separately. -/
theorem integrable_diag (hφ : PeriodicTest φ) (h0 : φ 0 = 0) (j : Fin 2) :
    Integrable (fun x => Vortex.lift (diag j) x * φ x) (torusVolume 2) := by
  obtain ⟨C, hc, hC⟩ := test_bound hφ h0
  have hi := ((radial_lines 0).integrable.abs.add (radial_lines 1).integrable.abs).const_mul C
  have hm : Measurable (diag j) := by unfold diag squareRadius; fun_prop
  refine hi.mono' ((hm.comp displacement_measurable).mul
    hφ.1.continuous.measurable).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have he : φ (displacement x) = φ x := congrFun (lift_test hφ) x
  have hu := hC _ (displacement_mem x)
  rw [he] at hu
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (diag_bound j (displacement x)) hu (abs_nonneg _)
    (div_nonneg one_pos.le (radius_nonneg _))).trans ?_
  simp only [Pi.add_apply, radial, abs_div, abs_of_nonneg (radius_nonneg _)]
  exact le_of_eq (by ring)

end

end SquareGreen

end JabinWang
