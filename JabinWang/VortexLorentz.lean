import JabinWang.InverseDistance
import JabinWang.LorentzKernel
import JabinWang.BiotSavart
import JabinWang.VortexSmooth

/-!
# The vortex as a weak L² interaction

The inverse-distance estimate gives another route to the two negative
Sobolev assumptions for the vortex, using Proposition 2 in place of the
explicit construction by coordinate primitives.
-/

namespace JabinWang.Vortex
open MeasureTheory Real

theorem coordinate_norm (x : Cell 2) (i : Fin 2) :
    ‖torusPoint x i‖ = |displacement x i| := by
  change ‖(x i : UnitAddCircle)‖ = |centered (x i)|
  rw [UnitAddCircle.norm_eq, centered_sub, round_eq]

theorem component_radius (x : Cell 2) (i : Fin 2) :
    |displacement x i| ≤ √(squareRadius (displacement x)) := by
  rw [radius_split i, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem velocity_distance (i : Fin 2) (x : Cell 2) :
    |velocity i x| * ‖torusPoint x‖ ≤ 1 := by
  have hm : ‖torusPoint x‖ ≤ √(squareRadius (displacement x)) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
      (coordinate_norm x j).le.trans (component_radius x j)
  have hn := radius_nonneg (displacement x)
  rw [velocity, abs_mul, rotation_abs, one_mul, radial, abs_div, abs_of_nonneg hn, div_mul_eq_mul_div]
  rcases hn.eq_or_lt with he | ht
  · rw [← he, div_zero]
    exact zero_le_one
  rw [div_le_iff₀ ht, one_mul]
  exact (mul_le_mul (component_radius x _) hm (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hn)

theorem biot_distance {R : Fin 2 → Cell 2 → ℝ} (α : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i x, |lift (R i) x| ≤ B) (i : Fin 2) (x : Cell 2) :
    |biotSavart α R i x| * ‖torusPoint x‖ ≤ |α| + B / 2 := by
  have hn : ‖torusPoint x‖ ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun j =>
      (coordinate_norm x j).le.trans (centered_abs_le _)
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans ?_
  rw [add_mul, abs_mul, mul_assoc]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (velocity_distance i x))
    ((mul_le_mul (hb i x) hn (norm_nonneg _) hB).trans_eq (by ring))

theorem Correction.weak_two {R : Fin 2 → Cell 2 → ℝ} (h : Correction R)
    (α : ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i x, |lift (R i) x| ≤ B)
    (hp : 0 < |α| + B / 2) (i : Fin 2) :
    LorentzBound (torusVolume 2) 2 (biotSavart α R i) (2 * (|α| + B / 2)) :=
  LorentzBound.of_inverseDistance hp ((h.biot_integrable α).measurable i)
    (ae_of_all _ (biot_distance α hB hb i))

theorem Correction.lorentz {R : Fin 2 → Cell 2 → ℝ} (h : Correction R) (α : ℝ) :
    ∃ B, LorentzKernel (biotSavart α R) 0 B 1 := by
  obtain ⟨B, hB, hb⟩ := h.bound
  have hb' (i x) : |lift (R i) x| ≤ B + 1 := (hb i x).trans (by linarith)
  exact ⟨_, LorentzKernel.of_divergenceFree
    (h.weak_two α (by positivity) hb' (by positivity)) (h.biot_mean α)
    (h.biot_integrable α).periodic (h.biot_divergence α)⟩

end JabinWang.Vortex
