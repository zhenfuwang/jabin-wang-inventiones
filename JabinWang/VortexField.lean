import JabinWang.VortexCircle
import JabinWang.CoordinateKernel

/-!
# The inverse-radius vortex on the unit torus

Use the centered half-open square to define the periodic displacement.
Each velocity component is integrable on the coordinate circles parallel
to its own axis, including the exceptional circle through the pole.
-/

namespace JabinWang.Vortex
open MeasureTheory Real Set

noncomputable def displacement (x : Cell 2) : Cell 2 := fun i => centered (x i)

theorem displacement_measurable : Measurable displacement :=
  measurable_pi_lambda _ fun i => centered_measurable.comp (measurable_pi_apply i)

theorem displacement_periodic (b : Fin 2 → ℤ) :
    Function.Periodic displacement (fun j => (b j : ℝ)) :=
  fun x => funext fun j => centered_periodic (b j) (x j)

theorem displacement_mem (x : Cell 2) :
    displacement x ∈ Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2) :=
  ⟨fun i => (centered_mem (x i)).1, fun i => (centered_mem (x i)).2.le⟩

theorem displacement_eq {x : Cell 2} (hx : ∀ i, x i ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    displacement x = x := funext fun i => centered_eq (hx i)

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

theorem other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> decide

noncomputable def squareRadius (x : Cell 2) : ℝ := x 0 ^ 2 + x 1 ^ 2

theorem radius_nonneg (x : Cell 2) : 0 ≤ squareRadius x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radius_continuous : Continuous squareRadius := by unfold squareRadius; fun_prop

theorem radius_split (i : Fin 2) (x : Cell 2) : squareRadius x = x i ^ 2 + x (other i) ^ 2 := by
  fin_cases i <;> simp [squareRadius, other, add_comm]

/-- The unrotated singular field, with value zero at the origin. -/
noncomputable def radial (i : Fin 2) (x : Cell 2) :=
  displacement x i / squareRadius (displacement x)

theorem radial_section (i : Fin 2) (x : Cell 2) :
    coordinateSection (radial i) (other i) x = sectionValue (displacement x i) := by
  funext s
  rw [coordinateSection, radial, radius_split (other i), other_other]
  simp only [sectionValue, displacement, Function.update_self, Function.update_of_ne (other_ne i).symm]

theorem radial_lines (i : Fin 2) : CoordinateL1 (radial i) (other i) π := by
  refine ⟨((measurable_pi_apply i).comp displacement_measurable).div
    (radius_continuous.measurable.comp displacement_measurable),
    fun b x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [radial, displacement_periodic b x]
  · rw [radial_section]
    exact section_integrable _
  · rw [radial_section]
    exact section_bound _

/-- Counterclockwise rotation by a quarter turn. -/
noncomputable def rotation (i : Fin 2) : ℝ := if i = 0 then -1 else 1

theorem rotation_abs (i : Fin 2) : |rotation i| = 1 := by
  unfold rotation
  split <;> simp

noncomputable def velocity (i : Fin 2) (x : Cell 2) := rotation i * radial (other i) x

theorem velocity_lines (i : Fin 2) : CoordinateL1 (velocity i) i π := by
  simpa only [velocity, other_other, rotation_abs, one_mul] using
    (radial_lines (other i)).const_mul (rotation i)

theorem velocity_absolute (i : Fin 2) : AbsolutePotential (velocity i) :=
  (velocity_lines i).absolutePotential

theorem velocity_on_square {x : Cell 2} (hx : ∀ i, x i ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    velocity 0 x = -(x 1) / (x 0 ^ 2 + x 1 ^ 2) ∧
    velocity 1 x = x 0 / (x 0 ^ 2 + x 1 ^ 2) := by
  simp [velocity, radial, displacement_eq hx, rotation, other, squareRadius, neg_div]

end JabinWang.Vortex
