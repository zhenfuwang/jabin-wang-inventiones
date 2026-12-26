import JabinWang.SliceAverages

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

/-- The relative score on a fixed time slice. -/
noncomputable def residual (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (s : ℝ)
    (i : Fin N) (x : Fin N → Cell d) : E :=
  w i (s, x) - ∑ j, score D r j (x i) • e j

noncomputable def difference (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (i : Fin N)
    (j : Fin d) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  component w e i j z - score D r j (z.2 i)

theorem residual_inner (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (he : Orthonormal ℝ e)
    (s : ℝ) (i : Fin N) (j : Fin d) (x : Fin N → Cell d) :
    ⟪residual D r w e s i x, e j⟫ = difference D r w e i j (s, x) := by
  simp [residual, difference, component, inner_sub_left, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he]

private theorem combine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {f g a : Fin N → Fin m → Ω → ℝ} (hf : ∀ i k, Integrable (f i k) μ)
    (hg : ∀ i k, Integrable (g i k) μ) (he : ∀ i k z, f i k z + g i k z = a i k z) :
    (∑ i, ∑ k, ∫ z, f i k z ∂μ) / N + (∑ i, ∑ k, ∫ z, g i k z ∂μ) / N =
      (∑ i, ∑ k, ∫ z, a i k z ∂μ) / N := by
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← integral_add (hf i k) (hg i k)]
  exact integral_congr_ae (ae_of_all _ (he i k))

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
  refine combine (f := fun i k z => a i k z * fluct r (D.V k) i z) (fun i k =>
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
       (∑ i : Fin N, ∑ k, ∫ z, columnMean D r k (z.2 i) ∂particleSlice ρ s)) / N := by
  haveI := h.probability
  let μ := particleSlice ρ s
  let a := fun i k => difference D r w e i (col k)
  let b := fun (i : Fin N) k (z : ℝ × (Fin N → Cell d)) =>
    score D r (col k) (z.2 i) * fluct r (reversed D r k) i z - columnMean D r k (z.2 i)
  have ha (i k) : Integrable (a i k) μ := h.difference_integrable hs i _
  have hc (i k) : Integrable (fun z => columnMean D r k (z.2 i)) μ :=
    (bounded_cell_comp _ (hs.position i).measurable (h.columnMean_meas hv k)
      (h.columnMean_bound hv k)).integrable le_top
  have hb (i k) : Integrable (b i k) μ := by
    have hi := (bounded_cell_comp μ (hs.position i).measurable
      (h.score_meas (col k)) (h.score_bound _)).integrable le_top
    exact (weighted_centered_row (law r) hi (h.reversed_meas hv k)
      (h.reversed_bound hv k) i).1.sub (hc i k)
  have hscore (i k x) : ⟪residual D r w e s i x, matrixDirections e (fun _ _ => 1) k (x i)⟫ =
      a i k (s, x) := by
    rw [matrixDirections, one_smul, residual_inner D r w he]
  rw [h.score_expansion hm hp (h.reversed_meas hv) (h.reversed_bound hv) hscore ha,
    h.pair_expansion hm hp (g := b) (centered_average D r) hb]
  let f := fun i k z => a i k z * fluct r (reversed D r k) i z
  let g := fun i k z => component w e i (col k) z * fluct r (reversed D r k) i z
  have hg (i k) : Integrable (g i k) μ :=
    (weighted_centered_row (law r) ((hs.position i).integrable _)
      (h.reversed_meas hv k) (h.reversed_bound hv k) i).1
  have hf (i k) : Integrable (f i k) μ :=
    (weighted_centered_row (law r) (ha i k) (h.reversed_meas hv k) (h.reversed_bound hv k) i).1
  refine Eq.trans (combine (a := fun i k z => g i k z - columnMean D r k (z.2 i)) hf hb ?_) ?_
  · intro i k z
    simp only [a, b, g, difference]
    ring
  · congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => integral_sub (hg i k) (hc i k)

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
