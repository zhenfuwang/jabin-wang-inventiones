import Mathlib.MeasureTheory.Integral.Pi

/-!
# Two-coordinate marginals of a product law
-/

namespace JabinWang

open MeasureTheory

/-- Under the product law, distinct particle coordinates have joint law `μ.prod μ`. -/
theorem measurePreserving_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {N : ℕ} {a b : Fin N} (hne : b ≠ a) :
    MeasurePreserving (fun x : Fin N → X => (x a, x b))
      (Measure.pi fun _ => μ) (μ.prod μ) := by
  cases N with
  | zero => exact Fin.elim0 a
  | succ n =>
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ((MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin n => μ) s)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) a)

end JabinWang
