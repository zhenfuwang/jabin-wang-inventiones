import JabinWang.EnvelopeMoments
import JabinWang.EvenExponential
import JabinWang.PairExpansion

/-!
# The exponential law of large numbers for a doubly centered kernel

In Theorem 4 the averaging factor is `1 / N`, even though the sum contains
`N ^ 2` terms. Summing the factorial weights over joint supports yields
one estimate for every moment order and every positive particle count.
-/

namespace JabinWang
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {φ : X → X → ℝ} {g : X → ℝ} {N : ℕ} {B : ℝ}

/-- The exponent in (25). Both indices range over the full particle set. -/
noncomputable def meanInteraction (φ : X → X → ℝ) (x : Fin N → X) : ℝ :=
  pairSum φ x / N

section Envelope

variable [IsProbabilityMeasure μ] (hφ : Measurable (Function.uncurry φ)) (hc : DoubleCentered μ φ)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
  (hlp : LpGrowth μ g B) (hB : 0 ≤ B) (hN : 0 < N)

include hφ hc hg hb hlp hB hN

/-- A common normalized moment bound for the two ranges of Propositions 4 and 5. -/
theorem meanInteraction_moment_le (p : ℕ) :
    (∫ x : Fin N → X, meanInteraction φ x ^ p ∂(Measure.pi fun _ => μ)) / p.factorial ≤
      (4 * Real.exp 1 ^ 2 * B) ^ p := by
  conv_lhs => simp only [meanInteraction, div_pow, integral_div, ← div_mul_eq_div_div]
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr p.factorial_pos
  apply (div_le_iff₀ (mul_pos (pow_pos hn p) hf)).mpr
  refine (integral_pairSum_pow_le hφ hg hb (hlp.integrable_pow hg) hc
    (hlp.integral_pow_le hg hB) N p).trans ?_
  refine (mul_le_mul_of_nonneg_left (pairWeight_real_le N p)
    (by positivity : 0 ≤ (Real.exp 1 * B) ^ p)).trans_eq ?_
  simp only [sq, mul_pow]
  ring

/-- The two constants in Propositions 4 and 5. The common estimate above
gives both inequalities for every order, without a split at `4 * k = N`. -/
theorem propositions4_5 (k : ℕ) :
    let M := (∫ x : Fin N → X, meanInteraction φ x ^ (2 * k) ∂(Measure.pi fun _ => μ)) /
      (2 * k).factorial
    M ≤ (6 * Real.exp 1 ^ 2 * B) ^ (2 * k) ∧ M ≤ (1600 * B) ^ (2 * k) := by
  have h := meanInteraction_moment_le hφ hc hg hb hlp hB hN (2 * k)
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).trans
    norm_num
  have he : Real.exp 1 ≤ 4 := by
    calc
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_pos _).le hhalf
      _ = _ := by norm_num
  constructor
  · exact h.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (sq_nonneg _)) hB) _)
  · refine h.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hB) _)
    nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le he 2]

/-- Theorem 4 in envelope form. It suffices to control the integer norms of
any nonnegative envelope for the first variable. -/
theorem theorem4_of_envelope {γ : ℝ} (hγ : (4 * Real.exp 1 ^ 2 * B) ^ 2 ≤ γ) (hsmall : γ < 1) :
    Integrable (fun x : Fin N → X => Real.exp (meanInteraction φ x)) (Measure.pi fun _ => μ) ∧
    (∫ x : Fin N → X, Real.exp (meanInteraction φ x) ∂(Measure.pi fun _ => μ)) ≤
      2 / (1 - γ) := by
  have hf : Measurable (meanInteraction (N := N) φ) :=
    (measurable_pairSum hφ).div_const _
  refine integral_exp_le_of_even_moments hf ((sq_nonneg _).trans hγ) hsmall ?_ ?_
  · intro k
    simp only [meanInteraction, div_pow]
    exact (integrable_pairSum_pow hφ hg hb (hlp.integrable_pow hg) N (2 * k)).div_const _
  · intro k
    refine (meanInteraction_moment_le hφ hc hg hb hlp hB hN (2 * k)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hγ k

end Envelope

open scoped ENNReal

/-- The supremum in the second argument is pointwise. A bound on the entire
row for almost every first argument includes all diagonal evaluations. -/
noncomputable def rowSup (φ : X → X → ℝ) (x : X) : ℝ := ⨆ z, |φ x z|

/-- The supremum over all real exponents from Theorem 4. It takes values in
the extended nonnegative reals so that finiteness is a separate hypothesis. -/
noncomputable def lpRate (μ : Measure X) (g : X → ℝ) : ℝ≥0∞ :=
  ⨆ p : Set.Ici (1 : ℝ), eLpNorm g (ENNReal.ofReal p.val) μ / ENNReal.ofReal p.val

/-- Restrict the supremum over real exponents to the integer moments used above. -/
theorem lpGrowth_of_rate (hg : AEStronglyMeasurable g μ) (hfin : lpRate μ g < ⊤) :
    LpGrowth μ g (lpRate μ g).toReal := by
  intro n hn
  have hle : eLpNorm g (n : ℝ≥0∞) μ / n ≤ lpRate μ g := by
    let p : Set.Ici (1 : ℝ) := ⟨n, Set.mem_Ici.mpr (by exact_mod_cast hn)⟩
    simpa only [p, ENNReal.ofReal_natCast] using
      (le_iSup (fun q : Set.Ici (1 : ℝ) =>
        eLpNorm g (ENNReal.ofReal q.val) μ / ENNReal.ofReal q.val) p)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmul := (ENNReal.div_le_iff hn0 (by simp)).mp hle
  have htop : lpRate μ g * n < ⊤ := ENNReal.mul_lt_top hfin (by simp)
  refine ⟨⟨hg, hmul.trans_lt htop⟩, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm] using
    ENNReal.toReal_mono htop.ne hmul

/-- The choice of `γ` in the proof on page 45 of the preprint. -/
noncomputable def theorem4Gamma (B : ℝ) : ℝ :=
  (1600 ^ 2 + 36 * Real.exp 1 ^ 4) * B ^ 2

/-- Theorem 4, equations (24) and (25), with the published choice of constant.
The probability law can in particular be a density on the torus. -/
theorem theorem4 [IsProbabilityMeasure μ] (hφ : Measurable (Function.uncurry φ)) (hc : DoubleCentered μ φ)
    (hrows : ∀ᵐ x ∂μ, BddAbove (Set.range fun z => |φ x z|))
    (hg : AEStronglyMeasurable (rowSup φ) μ) (hfin : lpRate μ (rowSup φ) < ⊤)
    (hsmall : theorem4Gamma (lpRate μ (rowSup φ)).toReal < 1) (hN : 0 < N) :
    (∫ x : Fin N → X, Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, φ (x i) (x j))
      ∂(Measure.pi fun _ => μ)) ≤ 2 / (1 - theorem4Gamma (lpRate μ (rowSup φ)).toReal) := by
  have hpos (x : X) : 0 ≤ rowSup φ x := Real.iSup_nonneg fun _ => abs_nonneg _
  have hb : ∀ᵐ x ∂μ, ∀ z, |φ x z| ≤ rowSup φ x :=
    hrows.mono fun _ hx z => le_ciSup hx z
  have hγ (b : ℝ) : (4 * Real.exp 1 ^ 2 * b) ^ 2 ≤ theorem4Gamma b := by
    rw [mul_pow, theorem4Gamma]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg b)
    nlinarith [show 0 ≤ Real.exp 1 ^ 4 by positivity]
  have h := theorem4_of_envelope hφ hc hpos hb (lpGrowth_of_rate hg hfin)
    ENNReal.toReal_nonneg hN (hγ _) hsmall
  simpa only [meanInteraction, pairSum, div_eq_inv_mul, mul_one] using h.2

end JabinWang
