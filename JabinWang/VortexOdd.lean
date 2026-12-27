import JabinWang.VortexLorentz
import JabinWang.DelortPair

/-!
# Oddness of the localized torus vortex

At half periods the selected displacement need not be odd. The
cutoff vanishes on those seams. Away from them the displacement
changes sign exactly under reflection.
-/

namespace JabinWang.Vortex
open Inviscid

theorem centered_neg {u : ℝ} (hu : centered u ≠ -(1 / 2)) :
    centered (-u) = -centered u := by
  obtain ⟨hl, hr⟩ := centered_mem u
  have hm := lt_of_le_of_ne hl (Ne.symm hu)
  have he := centered_eq (s := -centered u) ⟨by linarith, by linarith⟩
  conv_rhs => rw [← he, centered_sub u]
  rw [neg_sub, sub_eq_neg_add, centered_periodic]

theorem radius_neg (x : Cell 2) :
    squareRadius (displacement (-x)) = squareRadius (displacement x) := by
  have he (i : Fin 2) : displacement (-x) i ^ 2 = displacement x i ^ 2 := by
    rw [← sq_abs, ← sq_abs (displacement x i), ← coordinate_norm, ← coordinate_norm]
    simp [torusPoint]
  rw [squareRadius, squareRadius, he, he]

theorem cutoff_odd (α : ℝ) (i : Fin 2) (x : Cell 2) :
    cutoffKernel α i (-x) = -cutoffKernel α i x := by
  by_cases h : 1 / 8 ≤ squareRadius (displacement x)
  · rw [cutoff_far α i h, cutoff_far α i (by rw [radius_neg]; exact h), neg_zero]
  have hu (j : Fin 2) : centered (x j) ≠ -(1 / 2) := by
    intro he
    apply h
    rw [radius_split j, show displacement x j = -(1 / 2) from he]
    linarith [sq_nonneg (displacement x (other j))]
  have hd (j : Fin 2) : displacement (-x) j = -displacement x j := centered_neg (hu j)
  rw [cutoff_radial]
  unfold lift rotatedRadial
  rw [radius_neg, hd]
  ring

theorem cutoff_velocity (α : ℝ) : OddVelocity (cutoffKernel α) |α| := by
  refine ⟨abs_nonneg _, cutoff_odd _, fun i x => ?_⟩
  rw [cutoff_eq, abs_mul, abs_mul, abs_of_nonneg cutoff.nonneg,
    mul_right_comm _ (cutoff _)]
  refine (mul_le_of_le_one_right (by positivity) cutoff.le_one).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (velocity_distance _ _)

end JabinWang.Vortex
