import JabinWang.Empirical

/-!
# Equation (27) for measurable kernels
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
  {φ : X → ℝ} {K : X → X → ℝ}

/-- The partition function in (27), with all pairs of labels retained. -/
noncomputable def partitionFunction (μ : Measure X) (K : X → X → ℝ) (N : ℕ) : ℝ :=
  ∫ x : Fin N → X, Real.exp
    (N * (∫ z, Function.uncurry K z ∂(empiricalLaw x).prod (empiricalLaw x)))
      ∂Measure.pi fun _ => μ

theorem partitionFunction_eq (hN : 0 < N) (hK : Measurable (Function.uncurry K)) :
    partitionFunction μ K N =
      ∫ x : Fin N → X, Real.exp (meanInteraction K x) ∂Measure.pi fun _ => μ := by
  unfold partitionFunction
  simp_rw [empirical_pair_eq hN _ hK]

theorem theorem4Gamma_dominates (b : ℝ) : (4 * Real.exp 1 ^ 2 * b) ^ 2 ≤ theorem4Gamma b := by
  rw [mul_pow, theorem4Gamma]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg b)
  nlinarith [show 0 ≤ Real.exp 1 ^ 4 by positivity]

variable [IsProbabilityMeasure μ] {g : X → ℝ} {B : ℝ}

theorem theorem4_empirical_of_envelope (hK : Measurable (Function.uncurry K))
    (hc : DoubleCentered μ K) (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
    (hlp : LpGrowth μ g B) (hB : 0 ≤ B) (hN : 0 < N)
    (hsmall : 4 * Real.exp 1 ^ 2 * B < 1) :
    Integrable (fun x : Fin N → X => Real.exp
      (N * (∫ z, Function.uncurry K z ∂(empiricalLaw x).prod (empiricalLaw x))))
        (Measure.pi fun _ => μ) ∧
      partitionFunction μ K N ≤ 2 / (1 - (4 * Real.exp 1 ^ 2 * B) ^ 2) := by
  have hs : (4 * Real.exp 1 ^ 2 * B) ^ 2 < 1 := by
    nlinarith [show 0 ≤ 4 * Real.exp 1 ^ 2 * B by positivity]
  rw [partitionFunction_eq hN hK]
  simp_rw [empirical_pair_eq hN _ hK]
  exact theorem4_of_envelope hK hc hg hb hlp hB hN le_rfl hs

theorem theorem4_empirical (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
    (hrows : ∀ᵐ x ∂μ, BddAbove (Set.range fun z => |K x z|))
    (hg : AEStronglyMeasurable (rowSup K) μ) (hfin : lpRate μ (rowSup K) < ⊤)
    (hsmall : theorem4Gamma (lpRate μ (rowSup K)).toReal < 1) (hN : 0 < N) :
    partitionFunction μ K N ≤ 2 / (1 - theorem4Gamma (lpRate μ (rowSup K)).toReal) := by
  rw [partitionFunction_eq hN hK]
  simpa only [meanInteraction,pairSum,div_eq_inv_mul,mul_one]
    using theorem4 hK hc hrows hg hfin hsmall hN

end JabinWang
