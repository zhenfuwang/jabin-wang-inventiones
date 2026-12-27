import JabinWang.Partition

/-!
# Integrating the signed Taylor series of equation (27)
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

/-- An integrable exponential of the absolute value dominates all
finite subsums of the Taylor expansion, even for a signed variable. -/
theorem hasSum_integral_exp_signed {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => Real.exp |f x|) μ) :
    HasSum (fun p : ℕ => (∫ x, f x ^ p ∂μ) / p.factorial) (∫ x, Real.exp (f x) ∂μ) := by
  let F := fun (p : ℕ) (x : X) => f x ^ p / p.factorial
  let G := fun (p : ℕ) (x : X) => |f x| ^ p / p.factorial
  have h (y : ℝ) : HasSum (fun p : ℕ => y ^ p / p.factorial) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ y
  have hG : Integrable (fun x => ∑' p, G p x) μ :=
    hi.congr (ae_of_all _ fun x => (h |f x|).tsum_eq.symm)
  have hF (p) : AEStronglyMeasurable (F p) μ :=
    ((hf.pow_const p).div_const _).aestronglyMeasurable
  have hle (p) : ∀ᵐ x ∂μ, ‖F p x‖ ≤ G p x := by
    filter_upwards with x
    simp [F,G,Real.norm_eq_abs]
  have hh := hasSum_integral_of_dominated_convergence G hF hle
    (ae_of_all _ fun x => (h |f x|).summable) hG (ae_of_all _ fun x => h (f x))
  simpa only [F,integral_div] using hh

variable [IsProbabilityMeasure μ]
variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem meanInteraction_exp_abs (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1)
    (hN : 0 < N) :
    Integrable (fun x : Fin N → X => Real.exp |meanInteraction K x|) (Measure.pi fun _ => μ) := by
  have hf : Measurable (meanInteraction (N := N) K) := (measurable_pairSum hK).div_const _
  have hs : (4 * Real.exp 1 ^ 2 * B) ^ 2 < 1 := by
    nlinarith [show 0 ≤ 4 * Real.exp 1 ^ 2 * B by positivity]
  refine (integral_exp_le_of_even_moments (show Measurable (fun x : Fin N → X => |meanInteraction K x|) from
    continuous_abs.measurable.comp hf) (sq_nonneg _) hs ?_ ?_).1
  · intro k
    simp_rw [(even_two_mul k).pow_abs]
    simp only [meanInteraction,div_pow]
    exact (integrable_pairSum_pow hK hg hb (hlp.integrable_pow hg) N _).div_const _
  · intro k
    simp_rw [(even_two_mul k).pow_abs,← pow_mul]
    exact meanInteraction_moment_le hK hc hg hb hlp hB hN _

theorem partitionFunction_series (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1)
    (hN : 0 < N) :
    HasSum (fun p : ℕ => (∫ x : Fin N → X, meanInteraction K x ^ p
      ∂Measure.pi fun _ => μ) / p.factorial) (partitionFunction μ K N) := by
  rw [partitionFunction_eq hN hK]
  exact hasSum_integral_exp_signed ((measurable_pairSum hK).div_const _)
    (meanInteraction_exp_abs hK hc hg hb hlp hB hsmall hN)

end JabinWang
