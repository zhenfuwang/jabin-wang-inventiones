import JabinWang.FormComparison

/-!
# Approximation in the quadratic form estimate
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

/-- Convergence of multiplication forms, uniform on the H¹ unit ball. -/
def FormApproximation (u : ℕ → Cell d → ℝ) (k : Cell d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, FormBound (fun x => u n x - k x) ε

/-- Approximation by bounded periodic functions in the same estimate. -/
def FormApproximable (k : Cell d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Cell d → ℝ, Measurable g ∧
    (∀ a : Fin d → ℤ, Function.Periodic g (fun j => (a j : ℝ))) ∧
    (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) ∧ FormBound (fun x => k x - g x) ε

theorem FormBound.neg (h : FormBound k C) : FormBound (fun x => -k x) C :=
  h.mono h.integrable.neg.aestronglyMeasurable (ae_of_all _ fun x => (abs_neg (k x)).le)

theorem FormBound.swap (h : FormBound (fun x => k x - g x) C) :
    FormBound (fun x => g x - k x) C := by
  simpa only [neg_sub] using h.neg

theorem FormBound.moment_small (hd : 1 < d) (hr : 1 < r) (hle : (d:ℝ)/2 ≤ r)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Cell d → ℝ, Measurable g →
      Integrable (fun x => ‖g x‖ ^ r) (torusVolume d) →
      (∫ x, ‖g x‖ ^ r ∂torusVolume d) ≤ δ → FormBound g ε := by
  obtain ⟨L,_,hL⟩ := Level.step_bounded
  have hp := Real.HolderConjugate.conjExponent hr
  let c := fun B => EnergyTest.constant d (Real.conjExponent r) B L
  have hc : Continuous c := by unfold c EnergyTest.constant; fun_prop
  have hz : c 0 = 0 := by simp [c,EnergyTest.constant]
  have ht : Tendsto c (𝓝[>] 0) (𝓝 (c 0)) := hc.continuousWithinAt
  rw [hz] at ht
  obtain ⟨B,hB,hb⟩ := ((eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds hε)))).exists
  have hB' : 0 < B := hB
  refine ⟨B ^ r,by positivity,fun g hm hi hu => ?_⟩
  exact ((WeakTail.of_moment (zero_lt_one.trans hr) hB' hm hi hu).formBound hp hd hle hL).bound
    (le_of_lt hb)

theorem FormApproximation.of_moments {u : ℕ → Cell d → ℝ}
    (hd : 1 < d) (hr : 1 < r) (hle : (d:ℝ)/2 ≤ r)
    (hm : ∀ n, Measurable (fun x => u n x - k x))
    (hi : ∀ n, Integrable (fun x => ‖u n x - k x‖ ^ r) (torusVolume d))
    (ht : Tendsto (fun n => ∫ x, ‖u n x - k x‖ ^ r ∂torusVolume d) atTop (𝓝 0)) :
    FormApproximation u k := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := FormBound.moment_small hd hr hle hε
  exact (ht.eventually (gt_mem_nhds hδ)).mono fun n hn => h _ (hm n) (hi n) (le_of_lt hn)

end JabinWang
