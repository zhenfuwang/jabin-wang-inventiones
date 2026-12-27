import JabinWang.ProjectionEnergy

/-!
# A higher order Efron–Stein inequality for product laws
-/

namespace JabinWang
namespace CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

/- Write a set function as a projection energy with some labels
permanently observed. This description is stable under taking any
coordinate difference. -/
private def Represented (μ : Measure X) (F : Finset (Fin N) → ℝ) : Prop :=
  ∃ (f : (Fin N → X) → ℝ) (R : Finset (Fin N)),
    Measurable f ∧ MemLp f 2 (law μ N) ∧ ∀ S, F S = energy μ f (S ∪ R)

private def step (i : Fin N) (F : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :=
  F (insert i S) - F (S.erase i)

variable {F : Finset (Fin N) → ℝ}

private theorem represented_step (h : Represented μ F) (i : Fin N) :
    Represented μ (step i F) := by
  obtain ⟨f,R,hf,hi,h⟩ := h
  by_cases hr : i ∈ R
  · refine ⟨0, ∅, measurable_const, MemLp.zero, fun S => ?_⟩
    have e : insert i S ∪ R = S.erase i ∪ R := by
      ext j
      by_cases hj : j = i <;> simp [hj,hr]
    simp [step,h,e,energy,keep]
  refine ⟨diff μ i f, insert i R, measurable_diff μ _ hf, diff_sq _ hf hi, fun S => ?_⟩
  have e : S ∪ insert i R = insert i S ∪ R := by ext; simp
  have a : (S ∪ insert i R).erase i = S.erase i ∪ R := by
    ext j
    by_cases hj : j = i <;> simp [hj,hr]
  rw [energy_diff i _ hf hi, a, e, step, h, h]

omit [IsProbabilityMeasure μ] in
private theorem represented_nonneg (h : Represented μ F) (S : Finset (Fin N)) :
    0 ≤ F S := by
  obtain ⟨f,R,_,_,h⟩ := h
  exact (energy_nonneg _ _ _).trans_eq (h S).symm

private theorem order_bound (S : Finset (Fin N)) (h : Represented μ F) (r : ℕ)
    (hz : ∀ A ⊆ S, A.card < r → F A = 0) :
    r * F S ≤ ∑ i ∈ S, (F S - F (S.erase i)) := by
  induction S using Finset.induction_on generalizing F r with
  | empty =>
    cases r with
    | zero => simp
    | succ r => simp [hz ∅ (Subset.refl _) (by simp)]
  | @insert i S hi ih =>
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      refine sum_nonneg fun j hj => ?_
      simpa only [step, insert_eq_of_mem hj] using
        represented_nonneg (represented_step h j) (insert i S)
    | succ r =>
      have a := ih h (r+1) (fun A ha => hz A (ha.trans (subset_insert _ _)))
      have b := ih (represented_step h i) r (by
        intro A ha hr
        have hn : i ∉ A := fun hi' => hi (ha hi')
        rw [step, erase_eq_of_notMem hn,
          hz (insert i A) (insert_subset_insert i ha) (by rw [card_insert_of_notMem hn]; omega),
          hz A (ha.trans (subset_insert _ _)) (by omega), sub_zero])
      have he (j) (hj : j ∈ S) :
          F (insert i S) - F ((insert i S).erase j) =
          (F S - F (S.erase j)) + (step i F S - step i F (S.erase j)) := by
        have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        have hn : i ∉ S.erase j := fun h' => hi (erase_subset _ _ h')
        simp only [step, erase_eq_of_notMem hi, erase_eq_of_notMem hn,
          erase_insert_of_ne hne]
        ring
      rw [sum_insert hi, erase_insert hi, sum_congr rfl he, sum_add_distrib]
      simp only [step, erase_eq_of_notMem hi, Nat.cast_succ] at b a ⊢
      linarith only [a,b]

/-- If all projections of order strictly below r vanish, summing the
losses upon deletion of one label recovers at least r times the energy.
This holds without exchangeability. -/
theorem sum_loss (hf : Measurable f) (hi : MemLp f 2 (law μ N))
    (S : Finset (Fin N)) (r : ℕ)
    (hz : ∀ A ⊆ S, A.card < r → energy μ f A = 0) :
    r * energy μ f S ≤ ∑ i ∈ S, (energy μ f S - energy μ f (S.erase i)) :=
  order_bound S (μ := μ) ⟨f,∅,hf,hi,fun A => by rw [union_empty]⟩ r hz

end CoordinateProjection

end JabinWang
