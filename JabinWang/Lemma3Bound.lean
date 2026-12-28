import JabinWang.CurvatureTransfer

/-!
# Lemma 3 at a prescribed matrix potential bound
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

/-- The three contributions to the constant in Lemma 3. The Hessian
uses its Frobenius norm and G may bound the gradient componentwise. -/
noncomputable def lemma3Cost (d : ℕ) (β c G A K B : ℝ) :=
  (d : ℝ) ^ 3 * (G / c) ^ 2 / β * K ^ 2 + (K * (A / c) + B)

set_option maxHeartbeats 700000 in
theorem lemma3_of_potential (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (h : Slice D r c G)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A)
    (hw : DiagonalPotential κ W K) (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) :
    |signedInteraction (particleSlice ρ s) κ r D.grad| ≤
      β / 4 * sliceFisher ρ u e r D.grad s +
      32 * Real.exp 1 ^ 2 * lemma3Cost d β c G A K B *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  haveI := h.probability
  have hK := hw.nonneg
  have hB := hd.nonneg
  have hc := h.positive
  have hA : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hg.first_moment.2
  have hz := h.curvature_cancellation hg hw hd
  have henv (x) : 0 ≤ 2 * curvatureEnvelope D r K B x :=
    (abs_nonneg _).trans (h.centered_curvature_bound hw hd x x)
  let C := d * (G / c) ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  let P : InteractionSplit (law r) :=
    ⟨d*d,translatedMatrix W,K,C / β,rowFluctuation (law r) (curvaturePair D r W f),
      (fun x => 2 * curvatureEnvelope D r K B x),2 * (K * (A / c) + B),
      translatedMatrix_measurable hw.measurable,hK,translatedMatrix_bound hw.entry,
      by positivity,hz.measurable_row,hz.centered,henv,
      ae_of_all _ (h.centered_curvature_bound hw hd),
      (h.curvature_growth hg hK hB).const_mul (by norm_num),by positivity⟩
  obtain ⟨R,hr⟩ := h.state
  have hi := h.matrix_transfer hs he hw hd
  have hq := hs.estimate hr hN hβ P (matrixDirections e (score D r)) hC rfl
    (matrix_projection_le he h.score_bound) ((congrArg abs hi).trans_le (abs_add_le _ _))
  have hH : 0 ≤ particleEntropy (torusVolume d) (ρ s) r :=
    ((hs.tilted hr hN).1.normalizedEntropy_nonneg N).trans_eq (hs.tilted hr hN).2
  refine hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  simp only [InteractionSplit.coefficient,P,C,lemma3Cost,Nat.cast_mul]
  have hh : 0 ≤ 16 * Real.exp 1 ^ 2 * ((d : ℝ) ^ 3 * (G / c) ^ 2 / β * K ^ 2) := by positivity
  linear_combination hh
end JabinWang
