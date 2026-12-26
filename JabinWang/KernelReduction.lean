import JabinWang.Theorem1
import JabinWang.HessianCancellation
import JabinWang.ScoreFluctuation

/-!
# The kernel decomposition in Section 2.6

Represent the divergence-free part by the divergence of a bounded matrix
`V`. The bounded part `U` is its own representative in (38), so its second
term vanishes. The input here is the signed expression after integration
by parts, before any Young or entropy estimates.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {X E : Type*} {N d : ℕ}

/-- Components of the two bounded potentials and the reference derivatives
at a fixed time. Matrix entries are in the order of `finProdFinEquiv`. -/
structure InteractionFields (X : Type*) (d : ℕ) where
  V : Fin (d * d) → X → X → ℝ
  U : Fin d → X → X → ℝ
  grad : Fin d → X → ℝ
  hess : Fin (d * d) → X → ℝ

/-- The coefficient multiplying `K + K²`. Here `G` bounds each logarithmic
derivative and `A` bounds the integer norm growth of the Hessian ratio. -/
noncomputable def interactionConstant (d : ℕ) (β G A : ℝ) : ℝ :=
  (d * G ^ 2 / β * (d * d : ℝ) + 1 / β * d) * (4 * Real.exp 1) ^ 2 +
    32 * Real.exp 1 ^ 2 * A

private theorem coefficient_bound {β G A K : ℝ} (hβ : 0 < β) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    (d * G ^ 2 / β * (d * d : ℝ) * (4 * Real.exp 1 * K) ^ 2 +
        16 * Real.exp 1 ^ 2 * (2 * K * A)) +
      (1 / β * d * (4 * Real.exp 1 * K) ^ 2 + 16 * Real.exp 1 ^ 2 * 0) ≤
      interactionConstant d β G A * (K + K ^ 2) := by
  unfold interactionConstant
  have h₁ : 0 ≤ (d * G ^ 2 / β * (d * d : ℝ) + 1 / β * d) * (4 * Real.exp 1) ^ 2 * K := by
    positivity
  have h₂ : 0 ≤ 32 * Real.exp 1 ^ 2 * A * K ^ 2 := by positivity
  linarith only [h₁, h₂]

variable [MeasurableSpace X] {ν μ : Measure X} {r : X → ℝ} {K G A c β : ℝ}

/-- The column identity tests the uncentered matrix against the unscaled
Hessian. It is the weak double divergence identity for this test function. -/
structure InteractionFields.Bounds (D : InteractionFields X d) (ν : Measure X) (K G A : ℝ) : Prop where
  matrix_meas : ∀ k, Measurable (Function.uncurry (D.V k))
  matrix_bound : ∀ k z y, |D.V k z y| ≤ K
  vector_meas : ∀ k, Measurable (Function.uncurry (D.U k))
  vector_bound : ∀ k z y, |D.U k z y| ≤ K
  gradient_bound : ∀ i z, |D.grad i z| ≤ G
  hessian_meas : ∀ k, Measurable (D.hess k)
  growth : LpGrowth ν (fun z => ∑ k, |D.hess k z|) A
  column : ∀ y, (∫ z, ∑ k, D.V k z y * D.hess k z ∂ν) = 0

namespace InteractionFields

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed interaction after the integrations by parts of Lemmas 3 and 4.
The vector part uses the same field on both sides of the divergence identity. -/
noncomputable def interaction (D : InteractionFields X d) (μ : Measure X)
    (r : X → ℝ) (f : (Fin N → X) → ℝ) (e : Fin d → E) (u : Fin N → (Fin N → X) → E) : ℝ :=
  scoreFluctuation μ f u (matrixDirections e (fun k z => D.grad k z / r z)) D.V +
    pairAverage μ f (tensorKernel μ D.V (fun k z => D.hess k z / r z) (fun _ _ => 0)) +
    scoreFluctuation μ f u (fun k _ => e k) D.U

/-- After integration by parts, the two terms satisfy the bounds required
by the entropy comparison. The bound is uniform in the particle count. -/
theorem reduction [SigmaFinite ν] {D : InteractionFields X d}
    {ρ : (Fin N → X) → ℝ} {e : Fin d → E} {u : Fin N → (Fin N → X) → E}
    (he : Orthonormal ℝ e) (hβ : 0 < β) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hc : 0 < c) (hr : ∀ z, c ≤ r z) (hrm : Measurable r) (hm : ∫ z, r z ∂ν = 1)
    (h : D.Bounds ν K G A)
    (hf : FiniteEntropyDensity
      (Measure.pi fun _ => ν.withDensity fun z => ENNReal.ofReal (r z))
      (fun x => ρ x / productDensity N r x))
    (hu : ∀ i, Integrable (fun x => ρ x / productDensity N r x * ‖u i x‖ ^ 2)
      (Measure.pi fun _ => ν.withDensity fun z => ENNReal.ofReal (r z))) :
    let μ := ν.withDensity fun z => ENNReal.ofReal (r z)
    let f := fun x => ρ x / productDensity N r x
    InteractionReduction ν ρ r (D.interaction μ r f e u) (relativeFisher μ f u) β
      (interactionConstant d β (G / c) (max 1 (1 / c) * A) * (K + K ^ 2)) := by
  intro μ f
  have hrp := fun z => hc.trans_le (hr z)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_mass (fun z => (hrp z).le) hm
  let b := fun k z => D.grad k z / r z
  let a := fun k z => D.hess k z / r z
  let R := max 1 (1 / c) * A
  have hb (i : Fin d) (z : X) : |b i z| ≤ G / c := by
    unfold b
    rw [abs_div, abs_of_pos (hrp z)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc (hr z)).trans
      (div_le_div_of_nonneg_right (h.gradient_bound i z) hc.le)
  have hR : 0 ≤ R := by unfold R; positivity
  have hgrowth : LpGrowth μ (fun z => ∑ k, |a k z|) R :=
    hessian_ratio_growth h.hessian_meas h.growth hc hr hrm
  have hcol (y : X) : (∫ z, ∑ k, rowFluctuation μ (D.V k) z y * a k z ∂μ) =
      ∫ z, rowFluctuation μ (fun _ _ => 0) z y ∂μ := by
    simp only [rowFluctuation, integral_zero, sub_zero]
    exact hessian_column_zero hrp hrm hm h.matrix_meas h.matrix_bound h.hessian_meas
      h.growth h.column y
  obtain ⟨hφ, hz, hg, henv, hlp⟩ := tensorKernel_spec (W := fun _ _ => 0)
    h.matrix_meas hK h.matrix_bound measurable_const (le_refl (0 : ℝ)) (by simp)
    (fun k => (h.hessian_meas k).div hrm) hgrowth hcol
  let P : InteractionSplit μ :=
    ⟨d * d, D.V, K, d * (G / c) ^ 2 / β, tensorKernel μ D.V a (fun _ _ => 0),
      (fun z => 2 * K * (∑ k, |a k z|) + 2 * 0), 2 * K * R + 2 * 0,
      h.matrix_meas, hK, h.matrix_bound, by positivity, hφ, hz, hg, ae_of_all _ henv,
      hlp, by positivity⟩
  let Q : InteractionSplit μ :=
    ⟨d, D.U, K, 1 / β, (fun _ _ => 0), (fun _ => 0), 0,
      h.vector_meas, hK, h.vector_bound, by positivity, measurable_const, by simp [DoubleCentered],
      (fun _ => le_rfl), ae_of_all _ fun _ _ => by simp, (fun _ _ => ⟨MemLp.zero, by simp⟩), le_rfl⟩
  refine ⟨relativeFisher_nonneg hf u, P, Q, ?_, ?_⟩
  · have hv := scoreFluctuation_le (W := matrixDirections e b) (μ := μ) (f := f)
      hf hu hβ (by positivity : 0 ≤ d * (G / c) ^ 2) (matrix_projection_le he hb)
      h.matrix_meas hK h.matrix_bound
    have hw := scoreFluctuation_le (W := fun k _ => e k) (μ := μ) (f := f)
      hf hu hβ zero_le_one (fun _ z => by simpa using vector_projection_le he z)
      h.vector_meas hK h.vector_bound
    have hpair := le_abs_self (pairAverage μ f P.φ)
    have hzero := abs_nonneg (pairAverage μ f Q.φ)
    dsimp only [interaction, InteractionSplit.remainder, P, Q, a, b] at *
    linarith only [hv, hw, hpair, hzero]
  · simp only [P, Q, InteractionSplit.coefficient, mul_zero, add_zero, Nat.cast_mul]
    simpa only [mul_zero, add_zero] using coefficient_bound (d := d) (G := G / c) hβ hR hK

end InteractionFields
end JabinWang
