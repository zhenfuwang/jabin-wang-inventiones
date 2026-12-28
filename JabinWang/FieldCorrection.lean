import JabinWang.FormDifference
import JabinWang.FieldMultiplier

/-!
# A bounded correction with the original distributional divergence
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {V : Fin d → Cell d → ℝ} {φ : Cell d → ℝ}

theorem BoundedDivergence.mean_zero (h : BoundedDivergence F f e) :
    (∫ x, f x ∂torusVolume d) = 0 := by
  simpa [cellPartial] using (h.divergence (fun _ => 1) ⟨contDiff_const,fun _ _ => rfl⟩).2

/-- A scalar representation used to preserve the prescribed divergence
when the solenoidal part of the external field is regularized. -/
structure FieldCorrection (V : Fin d → Cell d → ℝ) (f : Cell d → ℝ) : Prop where
  measurable : ∀ j, Measurable (V j)
  periodic : ∀ j, ∀ a : Fin d → ℤ, Function.Periodic (V j) (fun i => (a i : ℝ))
  bounded : ∀ j, MemLp (V j) ∞ (torusVolume d)
  parts : ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
    -(∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d)

theorem BoundedDivergence.correction (h : BoundedDivergence F f e) :
    ∃ V, FieldCorrection V f := by
  let hf := TorusMultiplier.of_top h.div_mem
  refine ⟨hf.field,hf.field_measurable,hf.field_periodic,hf.field_top,fun φ hφ => ?_⟩
  simpa only [h.mean_zero,zero_mul,zero_sub] using hf.parts φ hφ

namespace FieldCorrection

variable (h : BoundedDivergence F f e) (hv : FieldCorrection V f)

def remainder (F : Cell d → E) (e : Fin d → E) (V : Fin d → Cell d → ℝ)
    (j : Fin d) (x : Cell d) := fieldComponent F e j x - V j x

include h hv

theorem integrable (j) : Integrable (remainder F e V j) (torusVolume d) :=
  (h.component_integrable j).sub ((hv.bounded j).integrable le_top)

theorem invariant (j) (a : Fin d → ℤ) :
    Function.Periodic (remainder F e V j) (fun i => (a i : ℝ)) :=
  (h.component_periodic j a).sub (hv.periodic j a)

theorem solenoidal (hφ : PeriodicTest φ) :
    (∑ j, ∫ x, remainder F e V j x * cellPartial j φ x ∂torusVolume d) = 0 := by
  have hi (j : Fin d) :
      (∫ x, remainder F e V j x * cellPartial j φ x ∂torusVolume d) =
        (∫ x, ⟪F x,e j⟫ * cellPartial j φ x ∂torusVolume d) -
        (∫ x, V j x * cellPartial j φ x ∂torusVolume d) := by
    simp only [remainder,sub_mul]
    exact integral_sub ((hφ.partial j).integrable_mul_right (h.component_integrable j))
      ((hφ.partial j).integrable_mul_right ((hv.bounded j).integrable le_top))
  simp only [hi,sum_sub_distrib]
  exact sub_eq_zero.mpr (neg_injective
    ((h.distributional.externalField.divergence _ hφ).symm.trans (hv.parts φ hφ)))

end FieldCorrection

end

end JabinWang
