import JabinWang.SquareEntropy
import JabinWang.PairEntropy

/-!
# Interaction terms in Lemmas 3 and 4

After integration by parts and Young's inequality, the remaining terms
are a finite sum of squared empirical fluctuations and a signed pair
average. This module bounds their sum under the correlated law.
-/

namespace JabinWang
open MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
  {f : (Fin N → X) → ℝ}

/-- Data for one part of the kernel decomposition in Section 2.6.
For the matrix field, `m` counts its scalar entries. For the vector field,
it counts the coordinates. The coefficient `a` includes the factor from
Young's inequality. The envelope slope `D` is for the unscaled pair kernel. -/
structure InteractionSplit (μ : Measure X) where
  m : ℕ
  V : Fin m → X → X → ℝ
  B : ℝ
  a : ℝ
  φ : X → X → ℝ
  g : X → ℝ
  D : ℝ
  V_meas : ∀ k, Measurable (Function.uncurry (V k))
  B_nonneg : 0 ≤ B
  V_bound : ∀ k z y, |V k z y| ≤ B
  a_nonneg : 0 ≤ a
  φ_meas : Measurable (Function.uncurry φ)
  centered : DoubleCentered μ φ
  g_nonneg : ∀ z, 0 ≤ g z
  envelope : ∀ᵐ z ∂μ, ∀ y, |φ z y| ≤ g z
  growth : LpGrowth μ g D
  D_nonneg : 0 ≤ D

namespace InteractionSplit

/-- The two terms left after reserving a quarter of the Fisher dissipation. -/
noncomputable def remainder (P : InteractionSplit μ) (f : (Fin N → X) → ℝ) : ℝ :=
  P.a * (∑ k, meanSquare μ f (rowFluctuation μ (P.V k))) + |pairAverage μ f P.φ|

/-- The coefficient of the shifted relative entropy, independent of the particle count. -/
noncomputable def coefficient (P : InteractionSplit μ) : ℝ :=
  P.a * P.m * (4 * Real.exp 1 * P.B) ^ 2 + 16 * Real.exp 1 ^ 2 * P.D

/-- The entropy contributions of (33), (37), (39) and (40) with explicit constants. -/
theorem remainder_le [IsProbabilityMeasure μ] (P : InteractionSplit μ)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N) :
    P.remainder f ≤ P.coefficient *
      (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / (N : ℝ)) := by
  let H := normalizedEntropy N (Measure.pi fun _ => μ) f
  have hs := sum_le_sum (s := univ) (fun k _ =>
    meanSquare_rowFluctuation_le hf hN (P.V_meas k) P.B_nonneg (P.V_bound k))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hp := abs_pairAverage_le_of_growth hf hN P.φ_meas P.centered P.g_nonneg
    P.envelope P.growth P.D_nonneg
  have hd : H + 2 / (N : ℝ) ≤ 2 * (H + 1 / (N : ℝ)) := by
    have hH : 0 ≤ H := hf.normalizedEntropy_nonneg N
    rw [div_eq_mul_inv, one_div]
    linarith
  have h := hp.trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by positivity) P.D_nonneg))
  refine (add_le_add (mul_le_mul_of_nonneg_left hs P.a_nonneg) h).trans_eq ?_
  unfold coefficient H
  ring

end InteractionSplit

/-- The two parts of the kernel together spend at most half the dissipation.
The hypothesis `hsplit` records the analytic reduction at one time. -/
theorem interaction_le [IsProbabilityMeasure μ] (hf : FiniteEntropyDensity
    (Measure.pi fun _ => μ) f) (hN : 0 < N) {I F β C : ℝ} (hβ : 0 ≤ β) (hF : 0 ≤ F)
    (P Q : InteractionSplit μ)
    (hsplit : I ≤ β / 2 * F + P.remainder f + Q.remainder f)
    (hc : P.coefficient + Q.coefficient ≤ C) :
    I - β * F ≤ C * (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / (N : ℝ)) := by
  have h := mul_le_mul_of_nonneg_right hc
    (add_nonneg (hf.normalizedEntropy_nonneg N) (by positivity : 0 ≤ 1 / (N : ℝ)))
  linarith only [hsplit, P.remainder_le hf hN, Q.remainder_le hf hN, h, mul_nonneg hβ hF]

end JabinWang
