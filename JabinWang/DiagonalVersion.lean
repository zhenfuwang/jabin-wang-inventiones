import JabinWang.PeriodicCalculus

/-!
# Normalizing a potential on the diagonal

A singular interaction is tested at differences of particle positions.
The lattice represents self-interaction on the cover. Resetting the
potential on this countable set preserves every distributional identity.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {f : Cell d → ℝ} {B : ℝ}

/-- A periodic, pointwise bounded version vanishing on the lattice. -/
theorem periodic_zero_version [Nonempty (Fin d)] (hB : 0 ≤ B) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    ∃ g, Measurable g ∧ (∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))) ∧
      (∀ x, |g x| ≤ B) ∧ g 0 = 0 ∧ g =ᵐ[torusVolume d] f := by
  classical
  let S : Set (Cell d) := range (fun b : Fin d → ℤ => fun i => (b i : ℝ))
  have hc : S.Countable := countable_range _
  have h0 : (0 : Cell d) ∈ S := ⟨0, by ext; simp⟩
  have hs (x : Cell d) (b : Fin d → ℤ) :
      x + (fun i => (b i : ℝ)) ∈ S ↔ x ∈ S := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a - b, ?_⟩
      ext j
      have hx := congrFun ha j
      simp only [Pi.add_apply] at hx
      simp only [Pi.sub_apply, Int.cast_sub, hx, add_sub_cancel_right]
    · rintro ⟨a, rfl⟩
      exact ⟨a + b, by ext; simp⟩
  let g := fun x => if x ∈ S then 0 else if |f x| ≤ B then f x else 0
  have hgm : Measurable g := Measurable.ite hc.measurableSet measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
      hm measurable_const)
  refine ⟨g, hgm, ?_, ?_, if_pos h0, ?_⟩
  · intro b x
    simp only [g, hs x b, hp b x]
  · intro x
    unfold g
    split_ifs <;> first | assumption | exact (abs_zero.trans_le hB)
  · have hn : ∀ᵐ x ∂torusVolume d, x ∉ S := by
      simp only [ae_iff, not_not, setOf_mem_eq]
      exact (Measure.restrict_le_self S).trans_eq (hc.measure_zero volume) |>.antisymm bot_le
    filter_upwards [hn, hb] with x hx h
    exact (if_neg hx).trans (if_pos h)

end JabinWang
