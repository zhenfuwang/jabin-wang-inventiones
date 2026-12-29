import JabinWang.JFA.Mixture
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exceptional rows in independent systems of increasing size

A probability of at least 1/(n+1) is sufficient for infinitely many
occurrences. The coordinates within a single row can be dependent.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open ProbabilityTheory

theorem harmonic_events {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n)) (hi : iIndepSet E P)
    (hb : ∀ n, chance n ≤ (P (E n)).toReal) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∈ E n := by
  have hd : (∑' n, P (E n)) = ∞ := by
    by_contra h
    have hs : Summable chance := Summable.of_nonneg_of_le (fun n => (chance_mem n).1)
      hb (ENNReal.summable_toReal h)
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one] using
      (show Summable (fun n : ℕ => 1 / (n + 1 : ℝ)) from hs)
  have h1 := measure_limsup_eq_one hm hi hd
  have hh : ∀ᵐ ω ∂P, ω ∈ limsup E atTop := by
    rw [ae_iff]
    change P (limsup E atTop)ᶜ = 0
    rw [measure_compl (MeasurableSet.measurableSet_limsup hm)
      (by finiteness),measure_univ,h1,tsub_self]
  exact hh.mono fun _ hω => mem_limsup_iff_frequently_mem.mp hω

variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    (m : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (m n)]
    {A : ∀ n, Set (W n)}

theorem independent_rows (hm : ∀ n, MeasurableSet (A n)) :
    iIndepSet (fun n => Function.eval n ⁻¹' A n) (Measure.infinitePi m) := by
  have he (n) : MeasurableSet ((Function.eval n : (∀ i, W i) → W n) ⁻¹' A n) :=
    (hm n).preimage (measurable_pi_apply n)
  rw [iIndepSet_iff_meas_biInter he]
  intro s
  have h := iIndepFun_infinitePi (μ := m) (X := fun _ => id) (fun _ => measurable_id)
  exact h.meas_biInter (fun i _ => ⟨A i,hm i,rfl⟩)

theorem repeated_rows (hm : ∀ n, MeasurableSet (A n))
    (hb : ∀ n, chance n ≤ (m n).real (A n)) :
    ∀ᵐ ω ∂Measure.infinitePi m, ∃ᶠ n in atTop, ω n ∈ A n := by
  refine harmonic_events (fun n => (hm n).preimage (measurable_pi_apply n))
    (independent_rows m hm) fun n => ?_
  change chance n ≤ (Measure.infinitePi m (Function.eval n ⁻¹' A n)).toReal
  rw [(measurePreserving_eval_infinitePi m n).measure_preimage (hm n).nullMeasurableSet]
  exact hb n

end
end JabinWang.JFA.Examples
