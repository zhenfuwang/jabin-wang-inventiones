import JabinWang.TransposedCentering

/-!
# Transposition of the empirical average

Both raw potentials vanish on the diagonal. The mean-field subtraction
still has coefficient one, including when there is just one particle.
After interchanging the two particle sums the new mean vanishes against
the score, by the double-divergence identity.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {d N : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {c G K : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} {V : Cell d → Cell d → ℝ}
  {f : ℝ × (Fin N → Cell d) → ℝ}

/-- Integrability of a weighted empirical observable and its expansion
as the average of all ordered pairs from a given particle. -/
theorem weighted_row (hf : Integrable f μ) (hm : Measurable (Function.uncurry V))
    (hb : ∀ x y, |V x y| ≤ K) (i : Fin N) :
    Integrable (fun z => f z * empiricalRowMean V i z.2) μ ∧
    (∫ z, f z * empiricalRowMean V i z.2 ∂μ) =
      (∑ l, ∫ z, f z * V (z.2 i) (z.2 l) ∂μ) / N := by
  have hi (l : Fin N) : Integrable (fun z => f z * V (z.2 i) (z.2 l)) μ :=
    integrable_kernel_mul hf ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply l).comp measurable_snd) hm hb
  simp only [empiricalRowMean, ← mul_div_assoc, Finset.mul_sum]
  exact ⟨(integrable_finset_sum _ (fun l _ => hi l)).div_const _,
    by rw [integral_div, integral_finset_sum _ (fun l _ => hi l)]⟩

theorem weighted_centered_row (ν : Measure (Cell d)) [IsProbabilityMeasure ν]
    (hf : Integrable f μ) (hm : Measurable (Function.uncurry V))
    (hb : ∀ x y, |V x y| ≤ K) (i : Fin N) :
    Integrable (fun z => f z * empiricalRowMean (rowFluctuation ν V) i z.2) μ ∧
    (∫ z, f z * empiricalRowMean (rowFluctuation ν V) i z.2 ∂μ) =
      (∫ z, f z * empiricalRowMean V i z.2 ∂μ) -
      (∫ z, f z * (∫ y, V (z.2 i) y ∂ν) ∂μ) := by
  have hi := (weighted_row hf hm hb i).1
  have hj : Integrable (fun z => f z * (∫ y, V (z.2 i) y ∂ν)) μ :=
    hf.mul_of_top_left (mean_memLp _ ((measurable_pi_apply i).comp measurable_snd) ν hm hb)
  simp only [empiricalRowMean_centered, mul_sub]
  exact ⟨hi.sub hj, integral_sub hi hj⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

noncomputable def component (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  ⟪w i z, e j⟫

/-- Score and absolute-continuity information about one particle slice. -/
structure ScoredLaw (μ : Measure (ℝ × (Fin N → Cell d)))
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) : Prop where
  joint : JointScore μ w e
  displacement : RelativeAC μ
  position : ∀ i, ScoreObservation μ (fun z => z.2 i) (component w e i)

theorem scored_particleSlice {ρ : ℝ → (Fin N → Cell d) → ℝ} {s : ℝ}
    (hj : JointScore (particleSlice ρ s) w e) (hi : ∀ i, Integrable (w i) (particleSlice ρ s)) :
    ScoredLaw (particleSlice ρ s) w e :=
  ⟨hj, fun i l hil => relative_ae_particleSlice ρ s i l hil, fun i => hj.observation i (hi i)⟩

variable [IsProbabilityMeasure μ]

namespace Slice

private theorem transfer_pair (h : Slice D r c G) (hv : PairMatrix D K)
    (hs : ScoredLaw μ w e) (i l : Fin N) (k) :
    (∫ z, weight D r (fun z => z.2 i) (component w e i) k z * D.V k (z.2 i) (z.2 l) ∂μ) =
      -(∫ z, component w e l (col k) z * reversed D r k (z.2 l) (z.2 i) ∂μ) := by
  by_cases hil : i = l
  · subst l
    simp [reversed, hv.diagonal]
  · exact h.transfer hv (hs.position i) (hs.position l).measurable (hs.position l).integrable
      (hs.joint.pairTranslation hil) (hs.displacement i l hil) k

private theorem raw_transfer (h : Slice D r c G) (hv : PairMatrix D K)
    (hs : ScoredLaw μ w e) (k) :
    (∑ i, ∫ z, weight D r (fun z => z.2 i) (component w e i) k z *
      empiricalRowMean (D.V k) i z.2 ∂μ) =
    -(∑ i, ∫ z, component w e i (col k) z * empiricalRowMean (reversed D r k) i z.2 ∂μ) := by
  have ha (i) := (weighted_row (h.weight_integrable (hs.position i) k)
    (hv.meas k) (hv.bound k) i).2
  have hb (i) := (weighted_row ((hs.position i).integrable (col k))
    (h.reversed_meas hv k) (h.reversed_bound hv k) i).2
  simp_rw [ha, hb, fun i l => h.transfer_pair hv hs i l k, sum_neg_distrib, neg_div]
  rw [sum_neg_distrib, ← sum_div, ← sum_div, sum_comm]

/-- The scalar average left after changing the differentiated particle.
The sums range over all particles, including the centering of self-pairs. -/
theorem empirical_transfer (h : Slice D r c G) (hv : PairMatrix D K)
    (hs : ScoredLaw μ w e) :
    (∑ i, ∑ k, ∫ z, weight D r (fun z => z.2 i) (component w e i) k z *
      empiricalRowMean (rowFluctuation (law r) (D.V k)) i z.2 ∂μ) =
    -(∑ i, ∑ k, ∫ z, component w e i (col k) z *
      empiricalRowMean (rowFluctuation (law r) (reversed D r k)) i z.2 ∂μ) +
      ∑ i, ∑ k, ∫ z, columnMean D r k (z.2 i) ∂μ := by
  haveI := h.probability
  have ha (i k) := (weighted_centered_row (law r) (h.weight_integrable (hs.position i) k)
    (hv.meas k) (hv.bound k) i).2
  have hb (i k) := (weighted_centered_row (law r) ((hs.position i).integrable (col k))
    (h.reversed_meas hv k) (h.reversed_bound hv k) i).2
  have hraw :
      (∑ i, ∑ k, ∫ z, weight D r (fun z => z.2 i) (component w e i) k z *
        empiricalRowMean (D.V k) i z.2 ∂μ) =
      -(∑ i, ∑ k, ∫ z, component w e i (col k) z *
        empiricalRowMean (reversed D r k) i z.2 ∂μ) := by
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp_rw [h.raw_transfer hv hs, sum_neg_distrib]
  simp_rw [ha, hb, fun i k => h.mean_transfer hv (hs.position i) k]
  simp only [sum_sub_distrib, fun i => h.reversed_mean_zero hv (hs.position i), sub_zero,
    sum_neg_distrib, hraw]
  ring

end Slice
end JabinWang.FirstOrder
