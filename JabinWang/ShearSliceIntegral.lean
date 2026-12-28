import JabinWang.ShearSliceTest

/-!
# Integrating the first-coordinate slices and their transverse variation
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m : ℕ} {u g : Cell m → ℝ} {φ : Cell (m+1) → ℝ}

theorem slice_integral {f : Cell (m+1) → ℝ} (hf : Integrable f (torusVolume (m+1))) :
    Integrable (fun t => ∫ y, f (atLevel t y) ∂torusVolume m) (volume.restrict (Ico 0 1)) ∧
      (∫ t in Ico (0:ℝ) 1, ∫ y, f (atLevel t y) ∂torusVolume m) =
        ∫ x, f x ∂torusVolume (m+1) := by
  let μ := volume.restrict (Ico (0:ℝ) 1)
  have he (d : ℕ) : torusVolume d = Measure.pi (fun _ : Fin d => μ) :=
    Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  rw [he] at hf
  simp only [he]
  have h := (measurePreserving_piFinSuccAbove (fun _ => μ) (0 : Fin (m+1))).symm
  have hi := h.integrable_comp_of_integrable hf
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans (h.integral_comp' f)⟩

theorem slice_variation (hφ : PeriodicTest φ) :
    Integrable (fun t => testVariation (φ ∘ atLevel t)) (volume.restrict (Ico 0 1)) ∧
      (∫ t in Ico (0:ℝ) 1, testVariation (φ ∘ atLevel t)) ≤ testVariation φ := by
  let v := fun (j : Fin m) (t : ℝ) =>
    ∫ y, ‖cellPartial j.succ φ (atLevel t y)‖ ∂torusVolume m
  have he (t : ℝ) : testVariation (φ ∘ atLevel t) = ∑ j, v j t := by
    simp only [testVariation,slice_partial hφ,Function.comp_apply,v]
  have hi (j : Fin m) (_ : j ∈ Finset.univ) :
      Integrable (v j) (volume.restrict (Ico 0 1)) :=
    (slice_integral (hφ.partial j.succ).integrable.norm).1
  simp only [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi,testVariation,Fin.sum_univ_succ]
  exact le_add_of_nonneg_of_le (integral_nonneg fun _ => norm_nonneg _)
    (Finset.sum_congr rfl fun j _ =>
      (slice_integral (hφ.partial j.succ).integrable.norm).2).le

end

end Shear

end JabinWang
