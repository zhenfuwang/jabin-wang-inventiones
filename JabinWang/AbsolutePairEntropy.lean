import JabinWang.PairEntropy

/-!
# Absolute integrability of the empirical interaction

Theorem 4 for the two signs controls the exponential of the absolute
value of the ordered sum. The resulting bound also suffices to
integrate the signed observable in time.
-/

namespace JabinWang
open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {f : (Fin N → X) → ℝ} {φ : X → X → ℝ} {g : X → ℝ} {B C : ℝ}

theorem SmallDoubleCentered.absolute (hp : SmallDoubleCentered μ φ)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N) :
    Integrable (fun x => f x * meanInteraction φ x) (Measure.pi fun _ => μ) ∧
    (∫ x, f x * |meanInteraction φ x| ∂Measure.pi fun _ => μ) / N ≤
      normalizedEntropy N (Measure.pi fun _ => μ) f + 3 / N := by
  obtain ⟨hi, hp'⟩ := hp.exp_moment hN
  have hn : Integrable (fun x : Fin N → X => exp (-meanInteraction φ x))
      (Measure.pi fun _ => μ) ∧
      (∫ x : Fin N → X, exp (-meanInteraction φ x) ∂Measure.pi fun _ => μ) ≤ 4 := by
    simpa only [meanInteraction, pairSum, Finset.sum_neg_distrib, neg_div] using hp.neg.exp_moment hN
  have ht := hf.integrable_mul (Φ := meanInteraction φ) hi hn.1
  have ha : Integrable (fun x => f x * |meanInteraction φ x|) (Measure.pi fun _ => μ) := by
    refine ht.abs.congr ?_
    filter_upwards [hf.nonneg] with x hx
    exact (abs_mul _ _).trans (by rw [abs_of_nonneg hx])
  have he (x : Fin N → X) :
      exp |meanInteraction φ x| ≤ exp (meanInteraction φ x) + exp (-meanInteraction φ x) := by
    rcases le_total 0 (meanInteraction φ x) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (exp_pos _).le
  have hme : AEMeasurable (meanInteraction φ : (Fin N → X) → ℝ) (Measure.pi fun _ => μ) := by
    simpa [Function.comp_def] using hi.aemeasurable.log
  have hb : Integrable (fun x : Fin N → X => exp |meanInteraction φ x|)
      (Measure.pi fun _ => μ) :=
    (hi.add hn.1).mono' (by simpa only [Real.norm_eq_abs] using hme.norm.exp.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact he x)
  have hc : (∫ x : Fin N → X, exp |meanInteraction φ x| ∂Measure.pi fun _ => μ) ≤ 8 := by
    refine le_trans (integral_mono hb (hi.add hn.1) he) ?_
    simp only [Pi.add_apply, integral_add hi hn.1]
    linarith only [hp', hn.2]
  have hl : log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨ht, (hf.expectation_le N ha hb hc).trans
    (add_le_add_left (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)) _)⟩

theorem absolute_pair_of_growth (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (hN : 0 < N) (hφ : Measurable (Function.uncurry φ)) (hc : DoubleCentered μ φ)
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
    (hlp : LpGrowth μ g B) (hB : 0 ≤ B)
    (hC : 0 < C) (hCB : 8 * exp 1 ^ 2 * B ≤ C) :
    Integrable (fun x => f x * meanInteraction φ x) (Measure.pi fun _ => μ) ∧
    (∫ x, f x * |meanInteraction φ x| ∂Measure.pi fun _ => μ) / N ≤ C *
      (normalizedEntropy N (Measure.pi fun _ => μ) f + 3 / N) := by
  have hs : (4 * exp 1 ^ 2 * (C⁻¹ * B)) ^ 2 ≤ 1 / 2 := by
    have hm : 4 * exp 1 ^ 2 * (C⁻¹ * B) ≤ 1 / 2 := by
      field_simp
      linarith only [hCB]
    exact (pow_le_pow_left₀ (by positivity) hm 2).trans (by norm_num)
  obtain ⟨hi, he⟩ := (SmallDoubleCentered.of_scale hφ hc hg hb hlp hB
    (inv_pos.mpr hC).le hs).absolute hf hN
  have ht (x : Fin N → X) :
      meanInteraction (fun u v => C⁻¹ * φ u v) x = C⁻¹ * meanInteraction φ x := by
    simp only [meanInteraction, pairSum, Finset.mul_sum, ← mul_div_assoc]
  simp_rw [ht, abs_mul, abs_of_pos (inv_pos.mpr hC), mul_left_comm (f _) C⁻¹,
    integral_const_mul, mul_div_assoc] at he
  refine ⟨(hi.const_mul C).congr (ae_of_all _ fun x => ?_), (inv_mul_le_iff₀ hC).mp he⟩
  dsimp only
  rw [ht, mul_left_comm C, mul_inv_cancel_left₀ hC.ne']

end JabinWang
