import JabinWang.JFA.Fluctuation

/-!
# Theorem 3 of Jabin and Wang (2016)

The two cancellations in the kinetic remainder allow us to apply the
joint-support estimate from the Inventiones formalization. The factor two
in the envelope comes from subtracting the force field. The proof gives
the smallness threshold of the JFA paper with a smaller upper bound.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The dimensionless parameter in Theorem 3. -/
def ratio (M A : ℝ) : ℝ := 8 * Real.exp 1 ^ 2 * M * A

theorem ratio_nonneg {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) : 0 ≤ ratio M A := by
  unfold ratio
  positivity

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
  {μ : Measure Z} [IsProbabilityMeasure μ] {π : Z → X} {K : X → X → V} {S : Z → V}
  {M A : ℝ} {N : ℕ} (hK : BoundedForce K M) (hs : VelocityScore μ π S)
  (hl : LpGrowth μ (fun z => ‖S z‖) A) (ha : 0 ≤ A) (hn : 0 < N)

include hK hs hl

omit [CompleteSpace V] in
theorem remainder_pow_integrable (N p : ℕ) :
    Integrable (fun z => remainder μ π K S z ^ p) (iid μ N) := by
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK.nonneg
  have he : ∀ z, 0 ≤ 2 * M * ‖S z‖ := fun z => mul_nonneg h (norm_nonneg _)
  simp only [remainder, meanInteraction, div_pow]
  exact (integrable_pairSum_pow (fluctuation_measurable hK hs) he
    (ae_of_all μ fun z w => hK.fluctuation_le π S z w)
    ((hl.const_mul h).integrable_pow he) N p).div_const _

include ha hn

/-- Bound each signed moment, before imposing any smallness condition.
The proof covers both ranges in Section 2. -/
theorem remainder_moment (p : ℕ) :
    (∫ z, remainder μ π K S z ^ p ∂iid μ N) / p.factorial ≤ ratio M A ^ p := by
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK.nonneg
  have he : ∀ z, 0 ≤ 2 * M * ‖S z‖ := fun z => mul_nonneg h (norm_nonneg _)
  rw [show ratio M A = 4 * Real.exp 1 ^ 2 * (2 * M * A) by unfold ratio; ring]
  exact meanInteraction_moment_le (fluctuation_measurable hK hs)
    (fluctuation_centered hK hs) he (ae_of_all μ fun z w => hK.fluctuation_le π S z w)
    (hl.const_mul h) (mul_nonneg h ha) hn p

theorem remainder_even_moment (k : ℕ) :
    (∫ z, |remainder μ π K S z| ^ (2 * k) ∂iid μ N) / (2 * k).factorial ≤
      (ratio M A ^ 2) ^ k := by
  simp only [(even_two_mul k).pow_abs, ← pow_mul]
  exact remainder_moment hK hs hl ha hn _

/-- Absolute exponential control, also after rescaling the remainder.
No lower bound on the score, the force or the tilt is necessary. -/
theorem exponential_remainder {c : ℝ} (hc : 0 ≤ c) (hsmall : c * ratio M A < 1) :
    Integrable (fun z => Real.exp (c * |remainder μ π K S z|)) (iid μ N) ∧
    (∫ z, Real.exp (c * |remainder μ π K S z|) ∂iid μ N) ≤
      2 / (1 - (c * ratio M A) ^ 2) := by
  have hr := mul_nonneg hc (ratio_nonneg hK.nonneg ha)
  have hm : Measurable (remainder μ π K S (N := N)) :=
    (measurable_pairSum (fluctuation_measurable hK hs)).div_const _
  have hm' : Measurable (fun z : Fin N → Z => |remainder μ π K S z|) :=
    continuous_abs.measurable.comp hm
  refine integral_exp_le_of_even_moments (hm'.const_mul c) (sq_nonneg _)
    (by nlinarith) ?_ ?_
  · intro k
    simp only [mul_pow, (even_two_mul k).pow_abs]
    exact (remainder_pow_integrable hK hs hl N (2*k)).const_mul _
  · intro k
    simp only [mul_pow, (even_two_mul k).pow_abs, integral_const_mul, mul_div_assoc, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (remainder_moment hK hs hl ha hn (2*k)) (by positivity)

theorem theorem3_of_growth (hsmall : ratio M A < 1) :
    Integrable (fun z => Real.exp |remainder μ π K S z|) (iid μ N) ∧
    (∫ z, Real.exp |remainder μ π K S z| ∂iid μ N) ≤ 2 / (1 - ratio M A ^ 2) := by
  simpa only [one_mul] using exponential_remainder hK hs hl ha hn zero_le_one
    (by rwa [one_mul])

omit hl ha in
/-- Theorem 3 with the supremum over all real moment orders and the
numerical right hand side as printed in the paper. -/
theorem theorem3 (hfin : lpRate μ (fun z => ‖S z‖) < ⊤)
    (hsmall : M * (lpRate μ (fun z => ‖S z‖)).toReal < 1 / (8 * Real.exp 1 ^ 2)) :
    let r := ratio M (lpRate μ (fun z => ‖S z‖)).toReal
    Integrable (fun z => Real.exp |remainder μ π K S z|) (iid μ N) ∧
    (∫ z, Real.exp |remainder μ π K S z| ∂iid μ N) ≤ 5 + 6 * (r / (1 - r ^ 2)) ^ 2 := by
  let A := (lpRate μ (fun z => ‖S z‖)).toReal
  have hh : ratio M A < 1 := by
    rw [ratio, mul_assoc]
    exact (lt_div_iff₀' (by positivity : (0 : ℝ) < 8 * Real.exp 1 ^ 2)).mp hsmall
  obtain ⟨hi, he⟩ := theorem3_of_growth hK hs
    (lpGrowth_of_rate hs.measurable.norm.aestronglyMeasurable hfin) ENNReal.toReal_nonneg hn hh
  refine ⟨hi, he.trans ?_⟩
  have hr := ratio_nonneg hK.nonneg (show 0 ≤ A from ENNReal.toReal_nonneg)
  generalize ratio M A = r at hh hr ⊢
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  field_simp
  nlinarith [sq_nonneg (r ^ 2 - 1), sq_nonneg (r ^ 2)]

end
end JabinWang.JFA
