import JabinWang.ScoreRowsTransfer

/-!
# A first-order identity for the matrix part of the entropy production

The original score fluctuation and curvature term together equal the
negative of a transposed score fluctuation and a bounded pair average.
Both sides are normalized by the same particle count.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {s c G K : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

namespace Slice

variable [IsProbabilityMeasure (particleSlice ρ s)]

theorem difference_integrable (h : Slice D r c G)
    (hs : ScoredLaw (particleSlice ρ s) w e) (i j) :
    Integrable (difference D r w e i j) (particleSlice ρ s) :=
  ((hs.position i).integrable j).sub
    ((bounded_cell_comp _ (hs.position i).measurable (h.score_meas j) (h.score_bound j)).integrable
      le_top)

/-- Combine the two terms of the original matrix action before moving
the derivative. -/
theorem original_matrix (h : Slice D r c G) (hv : PairMatrix D K)
    (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    (hs : ScoredLaw (particleSlice ρ s) w e) (he : Orthonormal ℝ e) :
    scoreFluctuation (law r) (density ρ s r) (residual D r w e s)
        (matrixDirections e (score D r)) D.V +
      pairAverage (law r) (density ρ s r)
        (tensorKernel (law r) D.V (ratio D r) (fun _ _ => 0)) =
      (∑ i, ∑ k, ∫ z, weight D r (fun z => z.2 i) (component w e i) k z *
        fluct r (D.V k) i z ∂particleSlice ρ s) / N := by
  haveI := h.probability
  let μ := particleSlice ρ s
  let a := fun i k (z : ℝ × (Fin N → Cell d)) =>
    difference D r w e i (col k) z * score D r (row k) (z.2 i)
  let b := fun i k (z : ℝ × (Fin N → Cell d)) =>
    ratio D r k (z.2 i) * fluct r (D.V k) i z
  have ha (i k) : Integrable (a i k) μ :=
    (h.difference_integrable hs i (col k)).mul_of_top_left
      (bounded_cell_comp _ (hs.position i).measurable (h.score_meas _) (h.score_bound _))
  have hb (i k) : Integrable (b i k) μ :=
    (weighted_centered_row (law r) (h.ratio_integrable (hs.position i) k)
      (hv.meas k) (hv.bound k) i).1
  have hscore (i k x) : ⟪residual D r w e s i x, matrixDirections e (score D r) k (x i)⟫ =
      a i k (s, x) := by
    rw [matrixDirections, real_inner_smul_right, residual_inner D r w he, mul_comm]
  rw [h.score_expansion hm hp hv.meas hv.bound hscore ha,
    h.pair_expansion hm hp (g := b) (curvature_average D r) hb]
  refine combineRowIntegrals (f := fun i k z => a i k z * fluct r (D.V k) i z) (fun i k =>
    (weighted_centered_row (law r) (ha i k) (hv.meas k) (hv.bound k) i).1) hb ?_
  intro i k z
  simp only [a, b, weight, difference, add_mul]

/-- The same expansion on the transposed side. -/
theorem reversed_matrix (h : Slice D r c G) (hv : PairMatrix D K)
    (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    (hs : ScoredLaw (particleSlice ρ s) w e) (he : Orthonormal ℝ e) :
    scoreFluctuation (law r) (density ρ s r) (residual D r w e s)
        (matrixDirections e (fun _ _ => 1)) (reversed D r) +
      pairAverage (law r) (density ρ s r) (centered D r) =
      ((∑ i, ∑ k, ∫ z, component w e i (col k) z *
        fluct r (reversed D r k) i z ∂particleSlice ρ s) -
       (∑ i : Fin N, ∑ k, ∫ z, columnMean D r k (z.2 i) ∂particleSlice ρ s)) / N :=
  (h.rows hv).reversed_matrix (h.sliceChange hm hp) hs he

/-- The two second-order terms can be estimated using only first-order
coefficients after transposition. -/
theorem interaction_identity (h : Slice D r c G) (hv : PairMatrix D K)
    (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    (hs : ScoredLaw (particleSlice ρ s) w e) (he : Orthonormal ℝ e) :
    let u := residual D r w e s
    let f := density ρ s r
    D.spatialInteraction (torusVolume d) (ρ s) r e u =
      -(scoreFluctuation (law r) f u (matrixDirections e (fun _ _ => 1)) (reversed D r) +
        pairAverage (law r) f (centered D r)) +
      scoreFluctuation (law r) f u (fun k _ => e k) D.U := by
  intro u f
  refine congrArg (· + scoreFluctuation (law r) f u (fun k _ => e k) D.U)
    ((h.original_matrix hv hm hp hs he).trans ?_)
  rw [h.reversed_matrix hv hm hp hs he]
  unfold fluct
  rw [h.empirical_transfer hv hs]
  ring

end Slice
end JabinWang.FirstOrder
