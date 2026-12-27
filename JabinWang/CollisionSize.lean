import JabinWang.CollisionKernel
import JabinWang.PeriodicParts

/-!
# Centering an indicator potential

Subtracting a constant matrix leaves the action unchanged. For a
constant matrix restricted to a measurable interaction set, this
reduces the entrywise bound by a factor of two.
-/

namespace JabinWang
open MeasureTheory Set Finset

variable {d : ℕ} {ι : Type*} {K : CellAction d ι} {V : ι → Fin d → Cell d → ℝ}
  {u : Cell d → ℝ} {A : Fin d → Fin d → ℝ} {B : ℝ}

theorem IsPotential.sub_const (h : IsPotential K V)
    (hi : ∀ i j, Integrable (V i j) (torusVolume d)) (C : ι → Fin d → ℝ) :
    IsPotential K (fun i j x => V i j x - C i j) := by
  intro i φ hφ
  rw [h i φ hφ]
  refine congrArg Neg.neg (sum_congr rfl fun j _ => ?_)
  simp_rw [sub_mul]
  rw [integral_sub ((hφ.partial j).integrable_mul_right (hi i j))
    ((hφ.partial j).integrable.const_mul _), integral_const_mul, hφ.integral_partial,
    mul_zero, sub_zero]

theorem collision_constant_size (hu : AEMeasurable u (torusVolume d))
    (hB : 0 ≤ B) (hb : ∀ i j, |A i j| ≤ B) :
    PotentialSize (collisionKernel (fun i j _ => A i j) u) (B / 2) := by
  let V := collisionMatrix (fun i j _ => A i j) u
  have hm : ∀ i j, AEMeasurable (V i j) (torusVolume d) :=
    fun _ _ => aemeasurable_const.indicator₀ (nullMeasurableSet_le hu aemeasurable_const)
  have hi : ∀ i j, Integrable (V i j) (torusVolume d) := by
    intro i j
    refine Integrable.of_bound (hm i j).aestronglyMeasurable B (ae_of_all _ fun x => ?_)
    by_cases hx : u x ≤ 0 <;> simp [V, collisionMatrix, hx, Real.norm_eq_abs, hb, hB]
  refine ((potentialKernel_isPotential V).sub_const hi (fun i j => A i j / 2)).size_of_ae
    (div_nonneg hB (by norm_num)) (fun i j => (hm i j).sub aemeasurable_const) ?_
  intro i j
  refine ae_of_all _ fun x => ?_
  have he := div_le_div_of_nonneg_right (hb i j) (by norm_num : (0 : ℝ) ≤ 2)
  by_cases hx : u x ≤ 0
  · simpa [V, collisionMatrix, hx, sub_half, abs_div] using he
  · simpa [V, collisionMatrix, hx, abs_div] using he

theorem collision_constant_norm (hu : AEMeasurable u (torusVolume d))
    (ha : ∀ i j, A i j = -A j i)
    (hB : 0 ≤ B) (hb : ∀ i j, |A i j| ≤ B) :
    kernelNorm (collisionKernel (fun i j _ => A i j) u) ≤ B / 2 := by
  have hs : SkewOnCell (fun i j _ => A i j) := fun i j => ae_of_all _ fun _ => ha i j
  exact (collision_divergence hs u).norm_eq.trans_le (collision_constant_size hu hB hb).norm_le

end JabinWang
