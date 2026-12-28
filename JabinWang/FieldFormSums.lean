import JabinWang.FieldFormCriteria

/-!
# Stability of the two approximation criteria under additive perturbations
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

theorem FormMultiplier.sub (h : FormMultiplier k) (h' : FormMultiplier g) :
    FormMultiplier (fun x => k x - g x) := by
  simpa only [sub_eq_add_neg] using h.add (show FormMultiplier (fun x => -g x) from
    ⟨_,h'.choose_spec.neg⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F H : Cell d → E} {e : Fin d → E}

theorem FieldApproximable.add_iff (h : FieldApproximable H e) :
    FieldApproximable (F+H) e ↔ FieldApproximable F e := by
  have he (j) (x) : fieldComponent (F+H) e j x =
      fieldComponent F e j x + fieldComponent H e j x := inner_add_left _ _ _
  constructor
  · intro hf j
    simpa only [he,add_sub_cancel_right] using (hf j).sub (h j)
  intro hf j
  rw [funext (he j)]
  exact (hf j).add (h j)

theorem formComponents_add_iff (h : ∀ j, FormMultiplier (fieldComponent H e j)) :
    (∀ j, FormMultiplier (fieldComponent (F+H) e j)) ↔
      ∀ j, FormMultiplier (fieldComponent F e j) := by
  have he (j) (x) : fieldComponent (F+H) e j x =
      fieldComponent F e j x + fieldComponent H e j x := inner_add_left _ _ _
  constructor
  · intro hf j
    simpa only [he,add_sub_cancel_right] using (hf j).sub (h j)
  intro hf j
  rw [funext (he j)]
  exact (hf j).add (h j)

end

end JabinWang
