import JabinWang.SharpRow
import JabinWang.ScoreFluctuation
import JabinWang.WeakEntropy

/-!
# A centered row estimate in terms of the full particle entropy
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {f : (Fin N → X) → ℝ} {V : X → X → ℝ} {B : ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

theorem observable (hm : Measurable (Function.uncurry V))
    (hb : ∀ x y, |V x y| ≤ B) (i : Fin N) :
    BoundedObservable (empiricalRowMean V i) :=
  BoundedObservable.sum_div (f := fun j (x : Fin N → X) => V (x i) (x j))
    (fun j : Fin N =>
    ⟨hm.comp (show Measurable (fun x : Fin N → X => (x i,x j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)), B, fun _ => hb _ _⟩) N

theorem half_bound (hf : FiniteEntropyDensity ν f)
    (hm : Measurable (Function.uncurry V))
    (hb : ∀ x y, |V x y| ≤ 1 / 2) (hc : ∀ x, ∫ y, V x y ∂μ = 0) (i : Fin N) :
    (∫ x, f x * interactionEnergy V i x ∂ν) ≤ logPairing ν f f + 1 / 2 := by
  have hl := interactionEnergy_sharp hm (by norm_num : 0 ≤ (1:ℝ)/2) hb hc (by norm_num) i
  have hh : 1 / Real.sqrt (1 - 2 * ((1:ℝ)/2)^2) ≤ 3 / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 - 2 * ((1:ℝ)/2)^2),
      Real.sqrt_nonneg (1 - 2 * ((1:ℝ)/2)^2)]
  have ho := interaction_observable hm hb i
  have ht := hf.expectation_le 1 (ho.weighted hf.integrable) (ho.exponential.integrable _)
    (hl.trans hh)
  simp only [normalizedEntropy, Nat.cast_one, div_one] at ht
  exact ht.trans (add_le_add le_rfl (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]))

/-- One fixed row is allowed. No symmetry of the particle law is needed. -/
theorem row_bound (hf : FiniteEntropyDensity ν f)
    (hm : Measurable (Function.uncurry V)) (hB : 0 ≤ B)
    (hb : ∀ x y, |V x y| ≤ B) (hc : ∀ x, ∫ y, V x y ∂μ = 0) (i : Fin N) :
    (∫ x, f x * empiricalRowMean V i x ^ 2 ∂ν) ≤
      (2 * B)^2 / N * (logPairing ν f f + 1 / 2) := by
  rcases hB.eq_or_lt with h | h
  · subst B
    have hz (x y : X) : V x y = 0 := abs_nonpos_iff.mp (hb x y)
    simp [empiricalRowMean, hz]
  let A := fun x y => V x y / (2 * B)
  have hA : Measurable (Function.uncurry A) := hm.div_const _
  have ht : ∀ x y, |A x y| ≤ 1 / 2 := by
    intro x y
    unfold A
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * B),
      div_le_iff₀ (by positivity)]
    linarith [hb x y]
  have hz (x) : ∫ y, A x y ∂μ = 0 := by simp [A, integral_div, hc x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (half_bound hf hA ht hz i) (by positivity))
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  simp only [empiricalRowMean, interactionEnergy, A, ← Finset.sum_div]
  field_simp

end

end DivergenceEstimate

end JabinWang
