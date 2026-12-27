import JabinWang.CollisionKernel
import JabinWang.CoordinatePrimitive

/-!
# Two interfaces of a strip in the periodic cell

For the interaction region xⱼ ≤ a the cell seam contributes one
trace and the interior face contributes the opposite trace. This is
an identity on smooth periodic tests in every positive dimension.
-/

namespace JabinWang
open MeasureTheory Set

variable {n d : ℕ} {a : ℝ}

noncomputable def stripLevel (j : Fin d) (a : ℝ) (x : Cell d) := x j - a

theorem stripLevel_integrable (j : Fin d) (a : ℝ) : Integrable (stripLevel j a) (torusVolume d) := by
  apply integrable_coordinate (u := fun r => r - a)
  rw [restrict_Ico_eq_restrict_Ioc, ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one]
  exact (continuous_id.sub continuous_const).intervalIntegrable _ _

private theorem strip_integrable (a : ℝ) :
    Integrable ((Iic a).indicator (fun _ => (1 : ℝ))) (volume.restrict (Ico 0 1)) :=
  (integrable_const _).indicator measurableSet_Iic

private theorem strip_partial (ha : a ∈ Ioo (0 : ℝ) 1) (j : Fin (n + 1))
    {φ : Cell (n + 1) → ℝ} (hφ : PeriodicTest φ) :
    (∫ x, (Iic a).indicator (fun _ => (1 : ℝ)) (x j) * cellPartial j φ x
      ∂torusVolume (n + 1)) =
    ∫ y, φ (j.insertNth (α := fun _ => ℝ) a y) -
      φ (j.insertNth (α := fun _ => ℝ) 0 y) ∂torusVolume n := by
  have hp := integrable_coordinate (strip_integrable a) j
  rw [torus_integral_coord ((hφ.partial j).integrable_mul_right hp) j]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  obtain ⟨hd, hg, _⟩ := hφ.coord_line j y
  let g := fun r => cellPartial j φ (j.insertNth (α := fun _ => ℝ) r y)
  have he : Iic a ∩ Ico 0 1 = Icc 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt ha.2⟩⟩
  have hi (r : ℝ) : (Iic a).indicator (fun _ => (1 : ℝ)) r *
      cellPartial j φ (j.insertNth (α := fun _ => ℝ) r y) = (Iic a).indicator g r := by
    by_cases h : r ≤ a <;> simp [h, g]
  simp only [Fin.insertNth_apply_same, hi]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    he, ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ha.1.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hg.intervalIntegrable _ _)

theorem collision_strip_test (ha : a ∈ Ioo (0 : ℝ) 1)
    (A : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    {φ : Cell (n + 1) → ℝ} (hφ : PeriodicTest φ) :
    collisionKernel (fun l m _ => A l m) (stripLevel j a) i φ =
      A i j * ∫ y, φ (j.insertNth (α := fun _ => ℝ) 0 y) -
        φ (j.insertNth (α := fun _ => ℝ) a y) ∂torusVolume n := by
  have he (l : Fin (n + 1)) (x : Cell (n + 1)) :
      collisionMatrix (fun r m _ => A r m) (stripLevel j a) i l x =
        A i l * (Iic a).indicator (fun _ => (1 : ℝ)) (x j) := by
    by_cases hx : x j ≤ a <;> simp [collisionMatrix, stripLevel, hx]
  simp only [collisionKernel, potentialKernel, he, mul_assoc, integral_const_mul]
  rw [Finset.sum_eq_single j]
  · rw [strip_partial ha j hφ, ← mul_neg, ← integral_neg]
    simp only [neg_sub]
  · intro l _ hl
    rw [coordinate_transverse (strip_integrable a) (Ne.symm hl) hφ, mul_zero]
  · simp

end JabinWang
