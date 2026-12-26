import JabinWang.Entropy
import JabinWang.Theorem4

/-!
# Entropy control of the signed interaction

Apply Theorem 4 to both signs of the kernel under the product law. Lemma 1
then controls the expectation under a density of finite relative entropy.
The second division by `N` converts the exponent in (25) into the average
over all ordered pairs, including self-interactions.
-/

namespace JabinWang

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
  {f : (Fin N → X) → ℝ} {φ : X → X → ℝ} {g : X → ℝ} {B η : ℝ}

/-- Expectation of the pair sum divided by `N²`, under the density `f`. -/
noncomputable def pairAverage (μ : Measure X) (f : (Fin N → X) → ℝ) (φ : X → X → ℝ) : ℝ :=
  (∫ x, f x * meanInteraction φ x ∂(Measure.pi fun _ => μ)) / N

/-- Hypotheses of the envelope version of Theorem 4 at `γ = 1/2`. -/
def SmallDoubleCentered (μ : Measure X) (φ : X → X → ℝ) : Prop :=
  Measurable (Function.uncurry φ) ∧ DoubleCentered μ φ ∧
    ∃ (g : X → ℝ) (B : ℝ), (∀ x, 0 ≤ g x) ∧ (∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x) ∧
      LpGrowth μ g B ∧ 0 ≤ B ∧ (4 * Real.exp 1 ^ 2 * B) ^ 2 ≤ 1 / 2

theorem SmallDoubleCentered.neg (hp : SmallDoubleCentered μ φ) :
    SmallDoubleCentered μ (fun x y => -φ x y) := by
  obtain ⟨hφ, hc, g, B, hg, hb, hlp, hB, hsmall⟩ := hp
  refine ⟨hφ.neg, ⟨?_, ?_⟩, g, B, hg, ?_, hlp, hB, hsmall⟩
  · intro z
    rw [integral_neg, hc.1, neg_zero]
  · intro x
    rw [integral_neg, hc.2, neg_zero]
  · simpa only [abs_neg] using hb

theorem LpGrowth.const_mul (hlp : LpGrowth μ g B) (hη : 0 ≤ η) :
    LpGrowth μ (fun x => η * g x) (η * B) := by
  intro n hn
  obtain ⟨hm, hbound⟩ := hlp n hn
  refine ⟨hm.const_mul η, ?_⟩
  change (eLpNorm (η • g) (n : ℝ≥0∞) μ).toReal ≤ (n : ℝ) * (η * B)
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hη,
    mul_left_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left hbound hη

/-- A nonnegative tilt scales the envelope and its growth rate by the same factor. -/
theorem SmallDoubleCentered.of_scale (hφ : Measurable (Function.uncurry φ))
    (hc : DoubleCentered μ φ) (hg : ∀ x, 0 ≤ g x)
    (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x) (hlp : LpGrowth μ g B) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hsmall : (4 * Real.exp 1 ^ 2 * (η * B)) ^ 2 ≤ 1 / 2) :
    SmallDoubleCentered μ (fun x y => η * φ x y) := by
  refine ⟨hφ.const_mul η, ⟨?_, ?_⟩, (fun x => η * g x), η * B,
    (fun x => mul_nonneg hη (hg x)), ?_, hlp.const_mul hη, mul_nonneg hη hB, hsmall⟩
  · intro z
    rw [integral_const_mul, hc.1, mul_zero]
  · intro x
    rw [integral_const_mul, hc.2, mul_zero]
  · filter_upwards [hb] with x hx y
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hx y) hη

theorem pairAverage_const_mul (η : ℝ) :
    pairAverage μ f (fun x y => η * φ x y) = η * pairAverage μ f φ := by
  have h (x : Fin N → X) :
      meanInteraction (fun u v => η * φ u v) x = η * meanInteraction φ x := by
    simp only [meanInteraction, pairSum, Finset.mul_sum, ← mul_div_assoc]
  unfold pairAverage
  simp_rw [h, mul_left_comm (f _) η, integral_const_mul, mul_div_assoc]

variable [IsProbabilityMeasure μ]

/-- The product-law exponential moment is at most four for this choice of `γ`. -/
theorem SmallDoubleCentered.exp_moment (hp : SmallDoubleCentered μ φ) (hN : 0 < N) :
    Integrable (fun x : Fin N → X => Real.exp (meanInteraction φ x)) (Measure.pi fun _ => μ) ∧
    (∫ x : Fin N → X, Real.exp (meanInteraction φ x) ∂(Measure.pi fun _ => μ)) ≤ 4 := by
  obtain ⟨hφ, hc, g, B, hg, hb, hlp, hB, hsmall⟩ := hp
  have h := theorem4_of_envelope hφ hc hg hb hlp hB hN hsmall (by norm_num)
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Transfer the positive exponential moment to an upper bound under `f`. -/
theorem pairAverage_le (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hN : 0 < N) (hp : SmallDoubleCentered μ φ) :
    pairAverage μ f φ ≤ normalizedEntropy N (Measure.pi (fun _ : Fin N => μ)) f + 2 / (N : ℝ) := by
  obtain ⟨hi, hbound⟩ := hp.exp_moment hN
  have hi' : Integrable (fun x : Fin N → X => Real.exp (-meanInteraction φ x))
      (Measure.pi fun _ => μ) := by
    simpa only [meanInteraction, pairSum, Finset.sum_neg_distrib, neg_div] using
      (hp.neg.exp_moment hN).1
  have ho := hf.integrable_mul (Φ := meanInteraction φ) hi hi'
  exact (hf.expectation_le N ho hi hbound).trans
    (add_le_add_left (div_le_div_of_nonneg_right log_four_le_two (Nat.cast_nonneg _)) _)

/-- The signed pair average is controlled by entropy and a term of order `1/N`. -/
theorem abs_pairAverage_le (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hN : 0 < N) (hp : SmallDoubleCentered μ φ) :
    |pairAverage μ f φ| ≤ normalizedEntropy N (Measure.pi (fun _ : Fin N => μ)) f +
      2 / (N : ℝ) := by
  refine abs_le.mpr ⟨neg_le.mp ?_, pairAverage_le hf hN hp⟩
  simpa only [pairAverage, meanInteraction, pairSum, Finset.sum_neg_distrib,
    neg_div, mul_neg, integral_neg] using pairAverage_le hf hN hp.neg

/-- Choose a positive tilt small enough for Theorem 4 and undo it in the bound. -/
theorem abs_pairAverage_le_scaled (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hN : 0 < N) (hη : 0 < η) (hp : SmallDoubleCentered μ (fun x y => η * φ x y)) :
    |pairAverage μ f φ| ≤
      (normalizedEntropy N (Measure.pi (fun _ : Fin N => μ)) f + 2 / (N : ℝ)) / η := by
  have h := abs_pairAverage_le hf hN hp
  rwa [pairAverage_const_mul, abs_mul, abs_of_pos hη, mul_comm η, ← le_div_iff₀ hη] at h

/-- Undo the tilt using only the growth coefficient of the original
envelope. At slope zero every positive tilt is admissible. -/
theorem abs_pairAverage_le_of_growth (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hN : 0 < N) (hφ : Measurable (Function.uncurry φ)) (hc : DoubleCentered μ φ)
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
    (hlp : LpGrowth μ g B) (hB : 0 ≤ B) :
    |pairAverage μ f φ| ≤ 8 * Real.exp 1 ^ 2 * B *
      (normalizedEntropy N (Measure.pi fun _ => μ) f + 2 / (N : ℝ)) := by
  let D := normalizedEntropy N (Measure.pi fun _ => μ) f + 2 / (N : ℝ)
  have hD : 0 ≤ D := add_nonneg (hf.normalizedEntropy_nonneg N) (by positivity)
  rcases hB.eq_or_lt with hz | hp
  · subst B
    rw [mul_zero, zero_mul]
    by_contra! hpos
    let η := (D + 1) / |pairAverage μ f φ|
    have hη : 0 < η := by unfold η; positivity
    have h := abs_pairAverage_le_scaled hf hN hη
      (SmallDoubleCentered.of_scale hφ hc hg hb hlp hB hη.le (by norm_num))
    have hle := (le_div_iff₀ hη).mp h
    rw [mul_comm, show η * |pairAverage μ f φ| = D + 1 from div_mul_cancel₀ _ hpos.ne'] at hle
    exact (not_lt.mpr hle) (lt_add_one D)
  let c := 8 * Real.exp 1 ^ 2 * B
  have hpos : 0 < c := by unfold c; positivity
  have hs : (4 * Real.exp 1 ^ 2 * (c⁻¹ * B)) ^ 2 ≤ 1 / 2 := by
    have heq : 4 * Real.exp 1 ^ 2 * (c⁻¹ * B) = 1 / 2 := by
      unfold c
      field_simp
      ring
    rw [heq]
    norm_num
  have h := abs_pairAverage_le_scaled hf hN (inv_pos.mpr hpos)
    (SmallDoubleCentered.of_scale hφ hc hg hb hlp hB (inv_pos.mpr hpos).le hs)
  rwa [div_inv_eq_mul, mul_comm _ c] at h

end JabinWang
