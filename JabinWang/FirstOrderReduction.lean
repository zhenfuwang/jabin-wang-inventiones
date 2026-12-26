import JabinWang.MatrixTransfer

/-!
# First-order bound on the interaction

Apply the two concentration estimates to the transposed kernel. The
second-order regularity used for integration by parts disappears from
the coefficient in the entropy estimate.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset InteractionFields
open scoped RealInnerProductSpace

variable {N d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {s c G K β : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

/-- Coefficient of the interaction estimate. The argument g bounds each
component of the logarithmic gradient. -/
noncomputable def cost (d : ℕ) (β g : ℝ) : ℝ :=
  interactionConstant d β g (3 / 2 * (d : ℝ) ^ 2 * g ^ 2)

private theorem coefficient {g : ℝ} (hβ : 0 < β) (hK : 0 ≤ K) :
    ((d : ℝ) / β * (d * d : ℝ) * (4 * Real.exp 1 * (g * K)) ^ 2 +
        16 * Real.exp 1 ^ 2 * (3 * (d : ℝ) ^ 2 * g ^ 2 * K)) +
      (1 / β * d * (4 * Real.exp 1 * K) ^ 2 + 16 * Real.exp 1 ^ 2 * 0) ≤
      cost d β g * (K + K ^ 2) := by
  unfold cost interactionConstant
  have h₁ : 0 ≤ (d * g ^ 2 / β * (d * d : ℝ) + 1 / β * d) * (4 * Real.exp 1) ^ 2 * K := by
    positivity
  have h₂ : 0 ≤ 32 * Real.exp 1 ^ 2 * (3 / 2 * (d : ℝ) ^ 2 * g ^ 2) * K ^ 2 := by
    positivity
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

private theorem constant_growth {C : ℝ} (μ : Measure (Cell d)) [IsProbabilityMeasure μ]
    (hc : 0 ≤ C) : LpGrowth μ (fun _ => C) C := by
  have h : LpGrowth μ (fun _ => 0) 0 := fun _ _ => ⟨MemLp.zero, by simp⟩
  simpa only [zero_add] using h.add_const hc

namespace Slice

set_option maxHeartbeats 800000 in
/-- The bounded vector uses the ordinary fluctuation estimate. The matrix
uses the same estimate with its arguments exchanged, together with the
doubly centered scalar estimate. -/
theorem reduction (h : Slice D r c G) (hv : PairMatrix D K)
    (hb : D.FirstOrderBounds K G) (hG : 0 ≤ G) (he : Orthonormal ℝ e)
    (hβ : 0 < β) (hK : 0 ≤ K)
    (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    [IsProbabilityMeasure (particleSlice ρ s)]
    (hs : ScoredLaw (particleSlice ρ s) w e)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => law r) (density ρ s r))
    (hu : ∀ i, Integrable (fun x => density ρ s r x * ‖residual D r w e s i x‖ ^ 2)
      (Measure.pi fun _ => law r)) :
    let u := residual D r w e s
    InteractionReduction (torusVolume d) (ρ s) r
      (D.spatialInteraction (torusVolume d) (ρ s) r e u)
      (relativeFisher (law r) (density ρ s r) u) β (cost d β (G / c) * (K + K ^ 2)) := by
  intro u
  haveI := h.probability
  have hc := h.positive
  let f := density ρ s r
  let A := 3 * (d : ℝ) ^ 2 * (G / c) ^ 2 * K
  have hA : 0 ≤ A := by unfold A; positivity
  let P : InteractionSplit (law r) :=
    ⟨d * d, reversed D r, G / c * K, d / β, centered D r, fun _ => A, A,
      h.reversed_meas hv, by positivity, h.reversed_bound hv, by positivity,
      h.centered_meas hv, h.centered_cancellations hv, fun _ => hA,
      ae_of_all _ (h.centered_bound hv), constant_growth _ hA, hA⟩
  let Q : InteractionSplit (law r) :=
    ⟨d, D.U, K, 1 / β, (fun _ _ => 0), (fun _ => 0), 0,
      hb.vector_meas, hK, hb.vector_bound, by positivity, measurable_const,
      by simp [DoubleCentered], fun _ => le_rfl, ae_of_all _ fun _ _ => by simp,
      constant_growth _ le_rfl, le_rfl⟩
  refine ⟨relativeFisher_nonneg hf u, P, Q, ?_, ?_⟩
  · have hm' := abs_scoreFluctuation_le (μ := law r) (f := f) (u := u)
      (W := matrixDirections e (fun _ _ => 1)) hf hu hβ (Nat.cast_nonneg d)
      (fun x a => by
        simpa using matrix_projection_le (b := fun _ _ => (1 : ℝ)) (G := 1) he (by simp) x a)
      (h.reversed_meas hv) (by positivity) (h.reversed_bound hv)
    have hv' := scoreFluctuation_le (μ := law r) (f := f) (u := u)
      (W := fun k _ => e k) hf hu hβ zero_le_one (fun _ a => by simpa using vector_projection_le he a)
      hb.vector_meas hK hb.vector_bound
    have hp' := neg_le_abs (pairAverage (law r) f P.φ)
    have hz := abs_nonneg (pairAverage (law r) f Q.φ)
    have hn := neg_le_abs (scoreFluctuation (law r) f u
      (matrixDirections e (fun _ _ => 1)) (reversed D r))
    have hid := h.interaction_identity hv hm hp hs he
    change D.spatialInteraction (torusVolume d) (ρ s) r e u ≤
      β / 2 * relativeFisher (law r) f u + P.remainder f + Q.remainder f
    dsimp only [InteractionSplit.remainder, P, Q, u, f] at *
    linarith only [hid, hm', hv', hp', hz, hn]
  · simp only [P, Q, A, InteractionSplit.coefficient, Nat.cast_mul]
    exact coefficient hβ hK

/-- The instantaneous bound in the variables of the entropy evolution. -/
theorem spatial_bound (h : Slice D r c G) (hv : PairMatrix D K)
    (hb : D.FirstOrderBounds K G) (hG : 0 ≤ G) (he : Orthonormal ℝ e)
    (hN : 0 < N) (hβ : 0 < β) (hK : 0 ≤ K)
    (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    (hmass : (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hs : ScoredLaw (particleSlice ρ s) w e)
    (hend : EntropyEndpoint (Measure.pi fun _ => torusVolume d) (ρ s) (productDensity N r))
    (hi : ∀ i, Integrable (fun x => ρ s x * ‖residual D r w e s i x‖ ^ 2)
      (Measure.pi fun _ => torusVolume d))
    {B : ℝ} (hB : cost d β (G / c) ≤ B) :
    let u := residual D r w e s
    D.spatialInteraction (torusVolume d) (ρ s) r e u -
      β * ((∑ i, ∫ x, ρ s x * ‖u i x‖ ^ 2 ∂Measure.pi fun _ => torusVolume d) / N) ≤
      B * (K + K ^ 2) * (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  intro u
  haveI := particleSlice_probability hp hmass
  have hprod := withDensity_productDensity N (fun z => (h.pos z).le)
    h.continuous.measurable h.mass
  have hr := integral_productDensity N h.mass
  have hf := finiteEntropyDensity_ratio hend.nonneg hend.reference_nonneg hmass hr
    hend.support hend.integrable_log_ratio
  rw [hprod] at hf
  have heq (i : Fin N) := ratio_change hend.reference_nonneg hr hend.support
    (fun x => ‖u i x‖ ^ 2)
  simp_rw [hprod] at heq
  have hu (i : Fin N) : Integrable (fun x => density ρ s r x * ‖u i x‖ ^ 2)
      (Measure.pi fun _ => law r) := (heq i).2.mpr (hi i)
  have hF : relativeFisher (law r) (density ρ s r) u =
      (∑ i, ∫ x, ρ s x * ‖u i x‖ ^ 2 ∂Measure.pi fun _ => torusVolume d) / N := by
    unfold relativeFisher
    congr 1
    exact sum_congr rfl fun i _ => (heq i).1
  rw [← hF]
  obtain ⟨hn, P, Q, ha, hc⟩ := h.reduction hv hb hG he hβ hK hm hp hs hf hu
  have hred : InteractionReduction (torusVolume d) (ρ s) r
      (D.spatialInteraction (torusVolume d) (ρ s) r e u)
      (relativeFisher (law r) (density ρ s r) u) β (B * (K + K ^ 2)) :=
    ⟨hn, P, Q, ha, hc.trans (mul_le_mul_of_nonneg_right hB (by positivity))⟩
  exact hred.bound hN hβ.le hend hmass (fun x => (h.pos x).le) h.continuous.measurable h.mass

end Slice
end JabinWang.FirstOrder
