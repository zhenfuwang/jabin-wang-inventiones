import JabinWang.Cancellation
import JabinWang.ExponentialMoment
import JabinWang.MomentBound

/-!
# Exponential law of large numbers with a distinguished particle

This version of Theorem 3 uses an arbitrary probability law and a measurable
kernel with a pointwise bound, including on the diagonal. The proof sums
all Taylor orders using the support bound for words of length `2 * k`.
-/

namespace JabinWang
open Finset MeasureTheory

variable {X : Type*} {N : ℕ}

/-- The exponent of (22), written as a normalized square. -/
noncomputable def interactionEnergy (ψ : X → X → ℝ) (a : Fin N) (x : Fin N → X) : ℝ :=
  (∑ i, ψ (x a) (x i)) ^ 2 / N

theorem interactionEnergy_eq_double_sum (ψ : X → X → ℝ) (a : Fin N) (x : Fin N → X) :
    interactionEnergy ψ a x =
      (1 / (N : ℝ)) * ∑ i, ∑ j, ψ (x a) (x i) * ψ (x a) (x j) := by
  simp only [interactionEnergy, sq, ← mul_sum, ← sum_mul, div_eq_mul_inv, mul_comm, mul_one]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ψ : X → X → ℝ} {B : ℝ}

/-- A geometric majorant for every normalized moment, independent of `N`. -/
theorem interactionEnergy_moment_le (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (hc : ∀ z, ∫ y, ψ z y ∂μ = 0)
    (a : Fin N) (k : ℕ) :
    (∫ x, interactionEnergy ψ a x ^ k ∂(Measure.pi fun _ => μ)) / k.factorial ≤
      ((Real.exp 1 * B) ^ 2) ^ k := by
  conv_lhs => simp only [interactionEnergy, div_pow, ← pow_mul, integral_div, ← div_mul_eq_div_div]
  have hfull : (admissible a (2 * k)).card ≤ N ^ (2 * k) := by
    rw [← card_multiIndex]
    exact card_le_univ _
  have hN : 0 < N := a.pos
  refine le_trans ?_ (normalized_count_le hN hB (card_admissible_le a) hfull)
  exact div_le_div_of_nonneg_right (integral_sum_pow_le hψ hB hb hc a (2 * k)) (by positivity)

/-- A uniform estimate for the exponential integral for `exp 1 * B < 1`. -/
theorem interactionEnergy_exp_bound (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (hc : ∀ z, ∫ y, ψ z y ∂μ = 0)
    (hsmall : Real.exp 1 * B < 1) (a : Fin N) :
    Integrable (fun x => Real.exp (interactionEnergy ψ a x)) (Measure.pi fun _ => μ) ∧
    (∫ x, Real.exp (interactionEnergy ψ a x) ∂(Measure.pi fun _ => μ)) ≤
      (1 - (Real.exp 1 * B) ^ 2)⁻¹ := by
  have hmeas : Measurable (interactionEnergy ψ a) := by
    have h (i : Fin N) : Measurable (fun x : Fin N → X => x i) := measurable_pi_apply i
    have hs : Measurable (fun x : Fin N → X => ∑ i, ψ (x a) (x i)) :=
      Finset.measurable_sum univ fun i _ => hψ.comp ((h a).prodMk (h i))
    exact (hs.pow_const 2).div_const _
  have hpos : ∀ x, 0 ≤ interactionEnergy ψ a x :=
    fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hr : (Real.exp 1 * B) ^ 2 < 1 := pow_lt_one₀ (by positivity) hsmall (by decide)
  refine integrable_exp_and_integral_le_of_moments hmeas hpos (sq_nonneg _) hr ?_
    (interactionEnergy_moment_le hψ hB hb hc a)
  intro k
  simp only [interactionEnergy, div_pow, ← pow_mul]
  exact (integrable_sum_pow μ hψ hB hb a (2 * k)).div_const _

/-- A pointwise-bounded version of Theorem 3, (22). At the smallness threshold
of the paper, the geometric estimate gives the uniform upper bound `4 / 3`. -/
theorem theorem3_pointwise (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (hc : ∀ z, ∫ y, ψ z y ∂μ = 0)
    (hsmall : B < 1 / (2 * Real.exp 1)) (a : Fin N) :
    (∫ x : Fin N → X, Real.exp ((1 / (N : ℝ)) *
      ∑ i, ∑ j, ψ (x a) (x i) * ψ (x a) (x j)) ∂(Measure.pi fun _ => μ)) ≤ 4 / 3 := by
  have hhalf : Real.exp 1 * B < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mp hsmall
    linarith
  have hs : Real.exp 1 * B < 1 := hhalf.trans (by norm_num)
  simp_rw [← interactionEnergy_eq_double_sum]
  refine (interactionEnergy_exp_bound hψ hB hb hc hs a).2.trans ?_
  have hsq := pow_le_pow_left₀ (by positivity) hhalf.le 2
  have hlow : (3 : ℝ) / 4 ≤ 1 - (Real.exp 1 * B) ^ 2 := by linarith
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by norm_num) hlow).trans ?_
  norm_num

end JabinWang
