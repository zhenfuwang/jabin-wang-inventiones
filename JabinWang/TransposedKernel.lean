import JabinWang.ReferenceWeight

/-!
# Transposing a matrix interaction

The first coordinate of a pair carries one component of the reference
score. Moving the derivative to the second coordinate then exchanges
the two arguments of the potential. Its transposed weight uses just
the first derivative, and its diagonal is still zero.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset

variable {d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G K : ℝ}

/-- The features of the matrix potential used at a single time. -/
structure PairMatrix (D : InteractionFields (Cell d) d) (K : ℝ) : Prop where
  displacement : ∀ k, ∃ V : Cell d → ℝ, Measurable V ∧
    (∀ b : Fin d → ℤ, Function.Periodic V (fun l => (b l : ℝ))) ∧
    (∀ x, |V x| ≤ K) ∧ V 0 = 0 ∧ D.V k = fun x y => V (x - y)
  column : ∀ y, (∫ x, ∑ k, D.V k x y * D.hess k x ∂torusVolume d) = 0

theorem PairMatrix.meas (h : PairMatrix D K) (k) : Measurable (Function.uncurry (D.V k)) := by
  obtain ⟨V, hm, _, _, _, he⟩ := h.displacement k
  rw [he]
  exact hm.comp (measurable_fst.sub measurable_snd)

theorem PairMatrix.bound (h : PairMatrix D K) (k x y) : |D.V k x y| ≤ K := by
  obtain ⟨V, _, _, hb, _, he⟩ := h.displacement k
  rw [he]
  exact hb _

theorem PairMatrix.diagonal (h : PairMatrix D K) (k x) : D.V k x x = 0 := by
  obtain ⟨V, _, _, _, hz, he⟩ := h.displacement k
  simp only [he, sub_self, hz]

/-- Reversed displacement, weighted by the score at the original position. -/
noncomputable def reversed (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (k : Fin (d * d)) (x y : Cell d) : ℝ :=
  score D r (row k) y * D.V k y x

/-- The scalar column mean after multiplication by the other score. -/
noncomputable def columnMean (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (k : Fin (d * d)) (y : Cell d) : ℝ :=
  ∫ x, score D r (col k) x * reversed D r k x y ∂law r

/-- The original coefficient of a matrix entry, before translation. -/
noncomputable def weight {Ω : Type*} (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (X : Ω → Cell d) (u : Fin d → Ω → ℝ) (k : Fin (d * d)) (z : Ω) : ℝ :=
  (u (col k) z - score D r (col k) (X z)) * score D r (row k) (X z) +
    ratio D r k (X z)

@[simp] theorem weight_reference (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (k : Fin (d * d)) (x : Cell d) :
    weight D r id (score D r) k x = ratio D r k x := by simp [weight]

namespace Slice

theorem reversed_meas (h : Slice D r c G) (hv : PairMatrix D K) (k) :
    Measurable (Function.uncurry (reversed D r k)) :=
  ((h.score_meas _).comp measurable_snd).mul ((hv.meas k).comp measurable_swap)

theorem reversed_bound (h : Slice D r c G) (hv : PairMatrix D K) (k x y) :
    |reversed D r k x y| ≤ G / c * K := by
  rw [reversed, abs_mul]
  exact mul_le_mul (h.score_bound _ _) (hv.bound _ _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (h.score_bound (row k) y))

theorem columnMean_meas (h : Slice D r c G) (hv : PairMatrix D K) (k) :
    Measurable (columnMean D r k) := by
  haveI := h.probability
  have hm : Measurable (Function.uncurry fun x y =>
      score D r (col k) x * reversed D r k x y) :=
    ((h.score_meas _).comp measurable_fst).mul (h.reversed_meas hv k)
  exact hm.stronglyMeasurable.integral_prod_left.measurable

theorem columnMean_bound (h : Slice D r c G) (hv : PairMatrix D K) (k y) :
    |columnMean D r k y| ≤ G / c * (G / c * K) := by
  haveI := h.probability
  rw [columnMean, ← Real.norm_eq_abs]
  have hh (x) : ‖score D r (col k) x * reversed D r k x y‖ ≤ G / c * (G / c * K) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h.score_bound _ _) (h.reversed_bound hv _ _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (h.score_bound (col k) x))
  simpa using norm_integral_le_of_norm_le_const (ae_of_all (law r) hh)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → Cell d} {u v : Fin d → Ω → ℝ}

theorem weight_integrable (h : Slice D r c G) (ho : ScoreObservation μ X u) (k) :
    Integrable (weight D r X u k) μ := by
  have hi (j) := bounded_cell_comp μ ho.measurable (h.score_meas j) (h.score_bound j)
  exact (((ho.integrable _).sub ((hi _).integrable le_top)).mul_of_top_left (hi _)).add
    (h.ratio_integrable ho k)

/-- Identity for one matrix entry. This is the step which removes the
Hessian from the empirical average. -/
theorem transfer (h : Slice D r c G) (hv : PairMatrix D K)
    (ho : ScoreObservation μ X u) (hy : Measurable Y)
    (hi : ∀ j, Integrable (v j) μ) (hp : PairTranslation μ X Y u v)
    (hac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z - Y z)) (k) :
    (∫ z, weight D r X u k z * D.V k (X z) (Y z) ∂μ) =
      -(∫ z, v (col k) z * reversed D r k (Y z) (X z) ∂μ) := by
  obtain ⟨V, hm, hper, hb, _, he⟩ := hv.displacement k
  obtain ⟨_, hs⟩ := h.slope_square ho k
  have ht := hp.by_parts ho.measurable hy (ho.integrable _) (hi _) hac ho.ac
    hm hper hb (h.score_meas _) (h.score_periodic _) (h.score_bound _)
    (h.slope_meas k) (h.slope_local k) (h.derivative k) hs
  refine Eq.trans (integral_congr_ae ?_) (ht.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards with z
    simp only [weight, slope, he]
    ring
  · filter_upwards with z
    simp only [reversed, he, mul_assoc]

end Slice
end JabinWang.FirstOrder
