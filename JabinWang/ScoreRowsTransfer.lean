import JabinWang.SliceAverages

/-!
# Matrix transposition without a reference Hessian
-/

namespace JabinWang
namespace FirstOrder

open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {M K c G s : ℝ}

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

theorem combineRowIntegrals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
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

namespace ScoreRows

variable [IsProbabilityMeasure (particleSlice ρ s)]

theorem difference_integrable (h : ScoreRows D r M K)
    (hs : ScoredLaw (particleSlice ρ s) w e) (i j) :
    Integrable (difference D r w e i j) (particleSlice ρ s) :=
  ((hs.position i).integrable j).sub
    ((bounded_cell_comp _ (hs.position i).measurable (h.score_meas j) (h.score_bound j)).integrable
      le_top)

/-- The same expansion on the transposed side. -/
theorem reversed_matrix (h : ScoreRows D r M K) (hlaw : SliceChange ρ s r)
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
    (bounded_cell_comp _ (hs.position i).measurable (h.column_meas k)
      (h.column_bound k)).integrable le_top
  have hb (i k) : Integrable (b i k) μ := by
    have hi := (bounded_cell_comp μ (hs.position i).measurable
      (h.score_meas (col k)) (h.score_bound _)).integrable le_top
    exact (weighted_centered_row (law r) hi (h.meas k)
      (h.bound k) i).1.sub (hc i k)
  have hscore (i k x) : ⟪residual D r w e s i x, matrixDirections e (fun _ _ => 1) k (x i)⟫ =
      a i k (s, x) := by
    rw [matrixDirections, one_smul, residual_inner D r w he]
  rw [hlaw.score_expansion (h.meas) (h.bound) hscore ha,
    hlaw.pair_expansion (g := b) (centered_average D r) hb]
  let f := fun i k z => a i k z * fluct r (reversed D r k) i z
  let g := fun i k z => component w e i (col k) z * fluct r (reversed D r k) i z
  have hg (i k) : Integrable (g i k) μ :=
    (weighted_centered_row (law r) ((hs.position i).integrable _)
      (h.meas k) (h.bound k) i).1
  have hf (i k) : Integrable (f i k) μ :=
    (weighted_centered_row (law r) (ha i k) (h.meas k) (h.bound k) i).1
  refine Eq.trans (combineRowIntegrals (a := fun i k z => g i k z - columnMean D r k (z.2 i)) hf hb ?_) ?_
  · intro i k z
    simp only [a, b, g, difference]
    ring
  · congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => integral_sub (hg i k) (hc i k)

end ScoreRows
end FirstOrder
end JabinWang
