import JabinWang.SkewPlane
import JabinWang.StripKernel

/-!
# A skew drift carried by two parallel hyperplanes
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace Skew

namespace Potential

variable {d m : ℕ} {a : ℝ}

def bandProfile (j : Fin d) (a : ℝ) (x : Cell d) : ℝ :=
  if Int.fract (x j) ≤ a then 1 else 0

def band (i j : Fin d) (a : ℝ) : Potential d where
  coeff := plane i j (bandProfile j a)
  measurable := by
    have hm : Measurable (bandProfile j a) :=
      Measurable.ite (measurableSet_le (measurable_pi_apply j).fract measurable_const)
        measurable_const measurable_const
    intro k l
    unfold plane
    split <;> split <;> exact Measurable.sub (by first | exact hm | exact measurable_const)
      (by first | exact hm | exact measurable_const)
  periodic := by
    intro k l u x
    simp only [plane, bandProfile, Pi.add_apply, Int.fract_add_intCast]
  skew := fun _ _ _ => by simp only [plane, neg_sub]
  size := 1
  nonneg := zero_le_one
  bound := by
    intro k l x
    refine (plane_bound i j k l _ _).trans ?_
    unfold bandProfile
    split <;> simp

/-- A scalar step gives a pair of opposite surface measures. Only the
component parallel to both interfaces survives. -/
theorem band_action {i j : Fin (m+1)} (hij : i ≠ j) (ha : a ∈ Ioo (0:ℝ) 1)
    (k : Fin (m+1)) {φ : Cell (m+1) → ℝ} (hφ : PeriodicTest φ) :
    potentialKernel (band i j a).coeff k φ =
      if k = i then ∫ y, φ (j.insertNth (α := fun _ => ℝ) 0 y) -
        φ (j.insertNth (α := fun _ => ℝ) a y) ∂torusVolume m else 0 := by
  let M := fun l r => (if l = i ∧ r = j then (1:ℝ) else 0) -
    (if r = i ∧ l = j then 1 else 0)
  have he : potentialKernel (band i j a).coeff k φ =
      collisionKernel (fun l r _ => M l r) (stripLevel j a) k φ := by
    refine congrArg Neg.neg (sum_congr rfl fun l _ => integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin (m+1) =>
      (measurableSet_Ico : MeasurableSet (Ico (0:ℝ) 1)))] with x hx
    by_cases h : x j ≤ a <;>
      simp [band, plane, bandProfile, Int.fract_eq_self.mpr (hx j trivial), M,
        collisionMatrix, stripLevel, h]
  rw [he,collision_strip_test ha M k j hφ]
  by_cases h : k = i <;> simp [M,h,hij,Ne.symm hij]

end Potential

end Skew

end

end JabinWang
