import JabinWang.Entropy
import JabinWang.CenteredFluctuation
import JabinWang.Theorem3

/-!
# Squared fluctuations in the entropy estimate

In (33) and (39), the reference law is the product of the one-particle
laws. The likelihood ratio can describe a correlated law. We apply
Theorem 3 separately at each particle, without a symmetry assumption.
-/

namespace JabinWang
open Finset MeasureTheory

variable {X : Type*} [MeasurableSpace X] {N : ℕ} {μ : Measure X}
  {f : (Fin N → X) → ℝ} {ψ V : X → X → ℝ} {B : ℝ}

/-- Mean over particles of the expected square of the empirical row mean.
The second division by `N` inside the sum turns the exponent into a square. -/
noncomputable def meanSquare (μ : Measure X) (f : (Fin N → X) → ℝ) (ψ : X → X → ℝ) : ℝ :=
  (∑ a : Fin N, (∫ x, f x * interactionEnergy ψ a x ∂(Measure.pi fun _ => μ)) / N) / N

theorem meanSquare_mul (μ : Measure X) (f : (Fin N → X) → ℝ) (ψ : X → X → ℝ) (c : ℝ) :
    meanSquare μ f (fun z y => c * ψ z y) = c ^ 2 * meanSquare μ f ψ := by
  have heq (a : Fin N) (x : Fin N → X) :
      f x * interactionEnergy (fun z y => c * ψ z y) a x =
        c ^ 2 * (f x * interactionEnergy ψ a x) := by
    simp only [interactionEnergy, ← mul_sum, mul_pow]
    ring
  unfold meanSquare
  simp_rw [heq, integral_const_mul, mul_div_assoc, ← mul_sum, mul_div_assoc]

variable [IsProbabilityMeasure μ]

/-- Theorem 3 and Lemma 1 at one distinguished particle. -/
theorem entropy_interactionEnergy_le (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hψ : Measurable (Function.uncurry ψ)) (hB : 0 ≤ B) (hb : ∀ z y, |ψ z y| ≤ B)
    (hc : ∀ z, ∫ y, ψ z y ∂μ = 0) (hs : Real.exp 1 * B ≤ 1 / 2) (a : Fin N) :
    (∫ x, f x * interactionEnergy ψ a x ∂(Measure.pi fun _ => μ)) / N ≤
      normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / N := by
  obtain ⟨hi, hle⟩ := interactionEnergy_exp_bound hψ hB hb hc (hs.trans_lt (by norm_num)) a
  have hi' : Integrable (fun x => Real.exp (-interactionEnergy ψ a x))
      (Measure.pi fun _ => μ) := by
    have hm : AEStronglyMeasurable (interactionEnergy ψ a) (Measure.pi fun _ => μ) := by
      simpa [Function.comp_def] using hi.aemeasurable.log.aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hm.aemeasurable.neg.exp.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have htwo : (1 - (Real.exp 1 * B) ^ 2)⁻¹ ≤ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hs 2
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - (Real.exp 1 * B) ^ 2)]
    linarith
  refine (hf.expectation_le N (hf.integrable_mul hi hi') hi (hle.trans htwo)).trans ?_
  apply add_le_add_left
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Average the single-particle estimate. -/
theorem meanSquare_le (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N)
    (hψ : Measurable (Function.uncurry ψ)) (hB : 0 ≤ B) (hb : ∀ z y, |ψ z y| ≤ B)
    (hc : ∀ z, ∫ y, ψ z y ∂μ = 0) (hs : Real.exp 1 * B ≤ 1 / 2) :
    meanSquare μ f ψ ≤ normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / N := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr
  refine (sum_le_sum (fun a _ => entropy_interactionEnergy_le hf hψ hB hb hc hs a)).trans_eq ?_
  simp [mul_comm, mul_add]

/-- Apply (33) or (39) to a scalar kernel before centering. The estimate
also covers a vanishing bound, without dividing by zero. -/
theorem meanSquare_rowFluctuation_le (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hN : 0 < N) (hV : Measurable (Function.uncurry V)) (hB : 0 ≤ B)
    (hb : ∀ z y, |V z y| ≤ B) :
    meanSquare μ f (rowFluctuation μ V) ≤ (4 * Real.exp 1 * B) ^ 2 *
      (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / N) := by
  rcases hB.eq_or_lt with hz | hp
  · subst B
    have hv (z y : X) : V z y = 0 := abs_nonpos_iff.mp (hb z y)
    simp [meanSquare, interactionEnergy, rowFluctuation, hv]
  obtain ⟨hm, hu, hc⟩ := rowFluctuation_spec (μ := μ) hV hB hb
  let c := 4 * Real.exp 1 * B
  have hpos : 0 < c := by unfold c; positivity
  have hsmall : Real.exp 1 * (c⁻¹ * (2 * B)) ≤ 1 / 2 := by
    unfold c
    apply le_of_eq
    field_simp
    ring
  have hs := meanSquare_le (ψ := fun z y => c⁻¹ * rowFluctuation μ V z y)
    hf hN (hm.const_mul _) (by positivity : 0 ≤ c⁻¹ * (2 * B))
    (fun z y => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      exact mul_le_mul_of_nonneg_left (hu z y) (inv_pos.mpr hpos).le)
    (fun z => by rw [integral_const_mul, hc, mul_zero]) hsmall
  rw [meanSquare_mul, inv_pow, inv_mul_le_iff₀ (pow_pos hpos 2)] at hs
  exact hs

end JabinWang
