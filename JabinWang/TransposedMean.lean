import JabinWang.TransposedKernel

/-!
# Cancellation of the transposed mean

Test the simultaneous translation identity on an independent product.
When the first position has the reference law, its two score factors
cancel, leaving the original double-divergence column identity. This
annihilates the contraction of the observed score with the transposed
mean, after summation over the matrix entries.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset

variable {d : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G K : ℝ}
  {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → Cell d} {Y : Λ → Cell d} {u : Fin d → Ω → ℝ} {v : Fin d → Λ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A bounded measurable kernel can multiply any integrable coefficient. -/
theorem integrable_kernel_mul {f : Ω → ℝ} {A B : Ω → Cell d}
    {V : Cell d → Cell d → ℝ} (hf : Integrable f μ)
    (hA : Measurable A) (hB : Measurable B) (hm : Measurable (Function.uncurry V))
    (hb : ∀ x y, |V x y| ≤ K) :
    Integrable (fun z => f z * V (A z) (B z)) μ :=
  hf.mul_of_top_left (memLp_top_of_bound
    (hm.comp (hA.prodMk hB)).aestronglyMeasurable K (ae_of_all _ fun z => hb (A z) (B z)))

namespace Slice

private theorem product_transfer (h : Slice D r c G) (hv : PairMatrix D K)
    (hx : ScoreObservation μ X u) (hy : ScoreObservation ν Y v) (k) :
    let a := fun z : Ω × Λ => weight D r X u k z.1 * D.V k (X z.1) (Y z.2)
    let b := fun z : Ω × Λ => v (col k) z.2 * reversed D r k (Y z.2) (X z.1)
    Integrable a (μ.prod ν) ∧ Integrable b (μ.prod ν) ∧
      (∫ z, a z ∂μ.prod ν) = -(∫ z, b z ∂μ.prod ν) := by
  intro a b
  have hX : Measurable (fun z : Ω × Λ => X z.1) := hx.measurable.comp measurable_fst
  have hY : Measurable (fun z : Ω × Λ => Y z.2) := hy.measurable.comp measurable_snd
  refine ⟨integrable_kernel_mul ((h.weight_integrable hx k).comp_fst ν)
    hX hY (hv.meas k) (hv.bound k), integrable_kernel_mul ((hy.integrable (col k)).comp_snd μ)
      hY hX (h.reversed_meas hv k) (h.reversed_bound hv k), ?_⟩
  exact h.transfer hv (hx.fst ν) hY (fun j => (hy.integrable j).comp_snd μ)
    (hx.score.pairTranslation hy.score hx.measurable hy.measurable hx.integrable hy.integrable)
    (hx.displacement hy.measurable) k

/-- The ordinary mean-field subtraction becomes the column mean of the
transposed interaction. -/
theorem mean_transfer (h : Slice D r c G) (hv : PairMatrix D K)
    (ho : ScoreObservation μ X u) (k) :
    (∫ z, weight D r X u k z * (∫ y, D.V k (X z) y ∂law r) ∂μ) =
      -(∫ z, columnMean D r k (X z) ∂μ) := by
  haveI := h.probability
  obtain ⟨ha, hb, he⟩ := h.product_transfer hv ho h.observation k
  rw [integral_prod _ ha, integral_prod _ hb] at he
  simpa only [id_eq, integral_const_mul, columnMean] using he

private theorem ratio_column (h : Slice D r c G) (hv : PairMatrix D K) (y : Cell d) :
    (∑ k, ∫ x, ratio D r k x * D.V k x y ∂law r) = 0 := by
  haveI := h.probability
  have hi (k) : Integrable (fun x => ratio D r k x * D.V k x y) (law r) :=
    integrable_kernel_mul (h.ratio_integrable h.observation k)
      measurable_id (measurable_const (a := y)) (hv.meas k) (hv.bound k)
  rw [← integral_finset_sum _ (fun k _ => hi k), h.change_law]
  refine Eq.trans (integral_congr_ae ?_) (hv.column y)
  filter_upwards with x
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by
    rw [ratio, ← mul_assoc, mul_div_cancel₀ _ (h.pos x).ne', mul_comm]

/-- The divergence-free part has no pairing with the score after
centering the reversed kernel. The statement also applies to the
reference score itself. -/
theorem reversed_mean_zero (h : Slice D r c G) (hv : PairMatrix D K)
    (ho : ScoreObservation μ X u) :
    (∑ k, ∫ z, u (col k) z * (∫ x, reversed D r k (X z) x ∂law r) ∂μ) = 0 := by
  haveI := h.probability
  let f := fun k z => ∫ x, ratio D r k x * D.V k x (X z) ∂law r
  have hi (k) : Integrable (f k) μ ∧ (∫ z, f k z ∂μ) =
      -(∫ z, u (col k) z * (∫ x, reversed D r k (X z) x ∂law r) ∂μ) := by
    obtain ⟨ha, hb, he⟩ := h.product_transfer hv h.observation ho k
    rw [integral_prod_symm _ ha, integral_prod_symm _ hb] at he
    refine ⟨?_, ?_⟩
    · simpa only [f, id_eq, weight_reference] using ha.integral_prod_right
    · simpa only [f, id_eq, integral_const_mul, weight_reference] using he
  have hz : (∑ k, ∫ z, f k z ∂μ) = 0 := by
    rw [← integral_finset_sum _ (fun k _ => (hi k).1)]
    simp only [f, h.ratio_column hv, integral_zero]
  simp_rw [fun k => (hi k).2, sum_neg_distrib, neg_eq_zero] at hz
  exact hz

/-- The sum of the column means is centered under the reference law. -/
theorem columnMean_zero (h : Slice D r c G) (hv : PairMatrix D K) :
    (∑ k, ∫ y, columnMean D r k y ∂law r) = 0 := by
  haveI := h.probability
  refine Eq.trans (sum_congr rfl fun k _ => ?_) (h.reversed_mean_zero hv h.observation)
  have hi : Integrable (fun z : Cell d × Cell d =>
      score D r (col k) z.1 * reversed D r k z.1 z.2) ((law r).prod (law r)) :=
    integrable_kernel_mul ((h.observation.integrable (col k)).comp_fst (law r))
      measurable_fst measurable_snd (h.reversed_meas hv k) (h.reversed_bound hv k)
  unfold columnMean
  rw [← integral_integral_swap hi]
  simp only [integral_const_mul, id_eq]

end Slice
end JabinWang.FirstOrder
