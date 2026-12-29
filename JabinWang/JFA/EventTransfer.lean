import JabinWang.JFA.EmpiricalTail

/-!
# Entropy bounds for a law supported on a rare event

A bounded indicator test extracts the cost of a specified event.
The estimate can also be applied to sets on which an observable
with a bounded exponential integral is large.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Real

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {p q : Z → ℝ}
    {s : Set Z} {b B : ℝ}

theorem exp_indicator [IsProbabilityMeasure m] (hs : MeasurableSet s) (b : ℝ) :
    Integrable (fun x => exp (s.indicator (fun _ => b) x)) m ∧
      (∫ x, exp (s.indicator (fun _ => b) x) ∂m) ≤ 1 + m.real s * exp b := by
  let g := s.indicator (fun _ => b)
  have hg : BoundedObservable g := by
    refine ⟨measurable_const.indicator hs,|b|,fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [g,hz]
  have hi := hg.exponential.integrable m
  have hj := (integrable_const (μ := m) (exp b)).indicator hs
  refine ⟨hi,(integral_mono hi ((integrable_const (1 : ℝ)).add hj) ?_).trans_eq ?_⟩
  · intro x
    by_cases hx : x ∈ s <;> simp [g,hx]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hj,integral_indicator_const _ hs]
    simp

theorem entropy_support (hp : Density m p) (hq : Density m q) (hf : densityKL m p q ≠ ∞)
    (hs : MeasurableSet s) (hu : lawOfDensity m p s = 1)
    (hb : (lawOfDensity m q).real s * exp b ≤ B) :
    b ≤ (densityKL m p q).toReal + B := by
  haveI := hq.probability
  let g := s.indicator (fun _ => b)
  have hg : BoundedObservable g := by
    refine ⟨measurable_const.indicator hs,|b|,fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [g,hz]
  have h := test_of_kl hp hq hf hg.measurable hg.bounded
  have hi : (∫ x, exp (g x) ∂lawOfDensity m q) ≤ 1 + B :=
    (exp_indicator hs b).2.trans (add_le_add le_rfl hb)
  have he : (∫ x, g x ∂lawOfDensity m p) = b := by
    unfold g
    rw [integral_indicator_const _ hs,measureReal_def,hu]
    simp
  rw [entropyTest,← hp.integral,← hq.integral,he] at h
  linarith

theorem exponential_event [IsProbabilityMeasure m] {g : Z → ℝ}
    (hi : Integrable (fun x => exp (g x)) m) (hb : (∫ x, exp (g x) ∂m) ≤ B)
    (hs : MeasurableSet s) (hu : ∀ z ∈ s, b ≤ g z) :
    m.real s * exp b ≤ B := by
  have he : (∫ x, s.indicator (fun _ => exp b) x ∂m) = m.real s * exp b := by
    rw [integral_indicator_const _ hs,smul_eq_mul]
  rw [← he]
  refine (integral_mono ((integrable_const _).indicator hs) hi fun x => ?_).trans hb
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact exp_le_exp.mpr (hu x hx)
  rw [indicator_of_notMem hx]
  exact (exp_pos _).le

theorem event_cost {α L n H : ℝ} (ha : 0 < α) (hL : 0 < L) (hn : 0 < n)
    (he : H / n + 2 / n ≤ L * (-log α / n + 2 / n))
    (hb : b ≤ H + B) : α ≤ exp (2 + B / L - b / L) := by
  have hh : H + 2 ≤ L * (-log α + 2) := by
    rw [← add_div,← add_div,← mul_div_assoc] at he
    exact (div_le_div_iff_of_pos_right hn).mp he
  rw [← log_le_iff_le_exp ha]
  field_simp
  linarith


end
end JabinWang.JFA
