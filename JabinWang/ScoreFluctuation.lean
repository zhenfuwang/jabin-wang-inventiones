import JabinWang.SquareEntropy
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The score term in the interaction estimate

The term A in (32) and (39) pairs the relative score of each particle
with a linear combination of centered empirical means. Cauchy–Schwarz
and Young's inequality reserve one quarter of the Fisher dissipation.
The remaining squares are exactly the observables of `SquareEntropy`.
-/

namespace JabinWang

open Finset MeasureTheory
open scoped RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {N m : ℕ} {μ : Measure X} {f : (Fin N → X) → ℝ} {β L B : ℝ}

/-- The empirical mean of the row selected by particle `i`, including the diagonal. -/
noncomputable def empiricalRowMean (ψ : X → X → ℝ) (i : Fin N) (x : Fin N → X) : ℝ :=
  (∑ j, ψ (x i) (x j)) / N

theorem meanSquare_eq_average (μ : Measure X) (f : (Fin N → X) → ℝ) (ψ : X → X → ℝ) :
    meanSquare μ f ψ =
      (∑ i, ∫ x, f x * empiricalRowMean ψ i x ^ 2 ∂(Measure.pi fun _ => μ)) / N := by
  have h (i : Fin N) (x : Fin N → X) :
      f x * empiricalRowMean ψ i x ^ 2 = f x * interactionEnergy ψ i x / N := by
    unfold empiricalRowMean interactionEnergy
    rw [div_pow]
    ring
  simp_rw [meanSquare, h, integral_div]

/-- Relative Fisher information per particle when `u` is the relative score
and `f` is the density with respect to the product law. -/
noncomputable def relativeFisher (μ : Measure X) (f : (Fin N → X) → ℝ)
    (u : Fin N → (Fin N → X) → E) : ℝ :=
  (∑ i, ∫ x, f x * ‖u i x‖ ^ 2 ∂(Measure.pi fun _ => μ)) / N

theorem relativeFisher_nonneg (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
    (u : Fin N → (Fin N → X) → E) : 0 ≤ relativeFisher μ f u :=
  div_nonneg (sum_nonneg fun _ _ => integral_nonneg_of_ae
    (hf.nonneg.mono fun _ hx => mul_nonneg hx (sq_nonneg _))) (Nat.cast_nonneg _)

/-- A square bound for the coefficients suffices even when `L = 0`. -/
private theorem young_sum (a b : Fin m → ℝ) {q : ℝ} (hq : 0 ≤ q) (hβ : 0 < β) (hL : 0 ≤ L)
    (ha : ∑ k, a k ^ 2 ≤ L * q) :
    |∑ k, a k * b k| ≤ β / 4 * q + L / β * ∑ k, b k ^ 2 := by
  have hb : 0 ≤ ∑ k, b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2 := sum_mul_sq_le_sq_mul_sq univ a b
    _ ≤ L * q * ∑ k, b k ^ 2 := mul_le_mul_of_nonneg_right ha hb
    _ = 4 * (β / 4 * q) * (L / β * ∑ k, b k ^ 2) := by field_simp
    _ ≤ _ := by nlinarith [sq_nonneg (β / 4 * q - L / β * ∑ k, b k ^ 2)]

private theorem integral_young_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g q : Ω → ℝ} {a b : Fin m → Ω → ℝ} (hg : ∀ᵐ x ∂P, 0 ≤ g x) (hq : ∀ x, 0 ≤ q x)
    (hβ : 0 < β) (hL : 0 ≤ L) (ha : ∀ x, ∑ k, a k x ^ 2 ≤ L * q x)
    (hi : Integrable (fun x => g x * q x) P)
    (hb : ∀ k, Integrable (fun x => g x * b k x ^ 2) P) :
    |∫ x, g x * ∑ k, a k x * b k x ∂P| ≤
      β / 4 * (∫ x, g x * q x ∂P) + L / β * ∑ k, ∫ x, g x * b k x ^ 2 ∂P := by
  have hs := integrable_finset_sum univ (fun k _ => hb k)
  rw [← integral_const_mul, ← integral_finset_sum univ (fun k _ => hb k),
    ← integral_const_mul (L / β), ← integral_add (hi.const_mul _) (hs.const_mul _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ?_ ?_)
  · exact (hi.const_mul _).add (hs.const_mul _)
  · filter_upwards [hg] with x hx
    rw [abs_mul, abs_of_nonneg hx, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (young_sum (fun k => a k x) (fun k => b k x) (hq x) hβ hL (ha x)) hx).trans_eq ?_
    ring

variable [IsProbabilityMeasure μ]

private theorem integrable_weighted_row_square
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) {V : X → X → ℝ}
    (hV : Measurable (Function.uncurry V)) (hB : 0 ≤ B) (hb : ∀ z y, |V z y| ≤ B)
    (i : Fin N) : Integrable (fun x => f x * empiricalRowMean (rowFluctuation μ V) i x ^ 2)
      (Measure.pi fun _ => μ) := by
  obtain ⟨hm, hu, _⟩ := rowFluctuation_spec (μ := μ) hV hB hb
  have h (j : Fin N) : Measurable (fun x : Fin N → X => x j) := measurable_pi_apply j
  have hm' : Measurable (empiricalRowMean (rowFluctuation μ V) i) := by
    exact (Finset.measurable_sum univ
      (fun j _ => hm.comp ((h i).prodMk (h j)))).div_const _
  refine hf.integrable.mul_of_top_left
    (memLp_top_of_bound (hm'.pow_const 2).aestronglyMeasurable ((2 * B) ^ 2) ?_)
  filter_upwards with x
  rw [norm_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [empiricalRowMean, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    div_le_iff₀ (Nat.cast_pos.mpr i.pos : (0 : ℝ) < N)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hu (x i) (x j)).trans_eq ?_)
  simp [mul_comm]

variable [InnerProductSpace ℝ E] {u : Fin N → (Fin N → X) → E} {W : Fin m → X → E}
  {V : Fin m → X → X → ℝ}

/-- Average the pairing with the centered empirical fields over all particles. -/
noncomputable def scoreFluctuation (μ : Measure X) (f : (Fin N → X) → ℝ)
    (u : Fin N → (Fin N → X) → E) (W : Fin m → X → E) (V : Fin m → X → X → ℝ) : ℝ :=
  (∑ i, ∫ x, f x * ∑ k, ⟪u i x, W k (x i)⟫ * empiricalRowMean (rowFluctuation μ (V k)) i x
    ∂(Measure.pi fun _ => μ)) / N

variable (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f)
  (hu : ∀ i, Integrable (fun x => f x * ‖u i x‖ ^ 2) (Measure.pi fun _ => μ))
  (hβ : 0 < β) (hL : 0 ≤ L) (hW : ∀ z a, ∑ k, ⟪a, W k z⟫ ^ 2 ≤ L * ‖a‖ ^ 2)
  (hV : ∀ k, Measurable (Function.uncurry (V k))) (hB : 0 ≤ B)
  (hb : ∀ k z y, |V k z y| ≤ B)

include hf hu hβ hL hW hV hB hb

/-- Bound the absolute value before using the exponential law of large numbers. -/
theorem abs_scoreFluctuation_le :
    |scoreFluctuation μ f u W V| ≤ β / 4 * relativeFisher μ f u +
      L / β * ∑ k, meanSquare μ f (rowFluctuation μ (V k)) := by
  have h (i : Fin N) := integral_young_sum
    (a := fun k x => ⟪u i x, W k (x i)⟫)
    (b := fun k => empiricalRowMean (rowFluctuation μ (V k)) i)
    (q := fun x => ‖u i x‖ ^ 2) hf.nonneg (fun _ => sq_nonneg _) hβ hL
    (fun x => hW (x i) (u i x)) (hu i)
    (fun k => integrable_weighted_row_square hf (hV k) hB (hb k) i)
  rw [scoreFluctuation, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine (div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)) (Nat.cast_nonneg _)).trans_eq ?_
  simp_rw [relativeFisher, meanSquare_eq_average]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, add_div,
    mul_div_assoc, mul_div_assoc, ← sum_div]

/-- The Fisher and squared fluctuation terms in (32) and (39). -/
theorem scoreFluctuation_le :
    scoreFluctuation μ f u W V ≤ β / 4 * relativeFisher μ f u +
      L / β * ∑ k, meanSquare μ f (rowFluctuation μ (V k)) :=
  (le_abs_self _).trans (abs_scoreFluctuation_le hf hu hβ hL hW hV hB hb)

end JabinWang
