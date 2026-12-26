import JabinWang.RegularizedKernel
import JabinWang.ParticleRows
import JabinWang.RelativeScore

/-!
# Removing self-interactions before regularization

For distinct particles a Lebesgue null set of displacements is negligible
under the particle law. Dominated convergence then applies to each weighted
row. The unsmoothed diagonal can be restored using the zero value of the
chosen representative at the origin.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped Topology ENNReal

variable {N d : ℕ}

/-- Absolute continuity of the law of every off-diagonal displacement. -/
def RelativeAC (μ : Measure (ℝ × (Fin N → Cell d))) : Prop :=
  ∀ (i l : Fin N), i ≠ l → ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) →
    ∀ᵐ z ∂μ, p (z.2 i - z.2 l)

/-- A weighted row of pair interactions. Its normalization is still N. -/
noncomputable def pairRow (μ : Measure (ℝ × (Fin N → Cell d))) (i : Fin N)
    (b : ℝ × (Fin N → Cell d) → ℝ) (k : Cell d → ℝ) : ℝ :=
  (∑ l ∈ univ.erase i, ∫ z, b z * k (z.2 i - z.2 l) ∂μ) / N

variable {μ : Measure (ℝ × (Fin N → Cell d))} {b : ℝ × (Fin N → Cell d) → ℝ}
  {k : Cell d → ℝ} {K : ℝ}

private theorem pair_integrable (i l : Fin N) (hb : Integrable b μ)
    (hm : Measurable k) (hB : ∀ x, ‖k x‖ ≤ K) :
    Integrable (fun z => b z * k (z.2 i - z.2 l)) μ := by
  have hπ : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l) := by fun_prop
  exact hb.mul_of_top_left (memLp_top_of_bound (hm.comp hπ).aestronglyMeasurable K
    (ae_of_all _ fun z => hB _))

theorem pairRow_eq (i : Fin N) (hb : Integrable b μ)
    (hm : Measurable k) (hB : ∀ x, |k x| ≤ K) (hz : k 0 = 0) :
    pairRow μ i b k = ∫ z, b z * particleRow k i z ∂μ := by
  unfold pairRow
  rw [← integral_finset_sum _ (fun l _ => pair_integrable i l hb hm hB), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [particleRow, empiricalRowMean, ← sum_erase_add _ (fun l => k (z.2 i - z.2 l))
    (mem_univ i), sub_self, hz, add_zero, ← Finset.mul_sum, mul_div_assoc]

/-- Only off-diagonal positions are used, so the kernel can have an
arbitrary value at the origin. -/
theorem pairRow_tendsto_offDiagonal (hac : RelativeAC μ) (i : Fin N) (hb : Integrable b μ)
    (hm : Measurable k) (hB : ∀ x, |k x| ≤ K) :
    Tendsto (fun n => pairRow μ i b (smoothSeq volume k n)) atTop
      (𝓝 (pairRow μ i b k)) := by
  have hi : LocallyIntegrable k volume :=
    (locallyIntegrable_const K).mono hm.aestronglyMeasurable
      (ae_of_all _ fun x => (hB x).trans (Real.le_norm_self _))
  refine (tendsto_finset_sum (univ.erase i) fun l hl => ?_).div_const _
  have hπ : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l) := by fun_prop
  refine tendsto_integral_of_dominated_convergence (fun z => ‖b z‖ * K) (fun n =>
    hb.aestronglyMeasurable.mul (((smoothSeq_smooth hi n).continuous.measurable.comp
      hπ).aestronglyMeasurable)) (hb.norm.mul_const K) (fun n => ae_of_all _ fun z => ?_) ?_
  · dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothSeq_bound hB n _) (norm_nonneg _)
  · filter_upwards [hac i l (mem_erase.mp hl).1.symm (smoothSeq_ae hi)] with z hz'
    exact hz'.const_mul _

theorem pairRow_tendsto (hac : RelativeAC μ) (i : Fin N) (hb : Integrable b μ)
    (hm : Measurable k) (hB : ∀ x, |k x| ≤ K) (hz : k 0 = 0) :
    Tendsto (fun n => pairRow μ i b (smoothSeq volume k n)) atTop
      (𝓝 (∫ z, b z * particleRow k i z ∂μ)) := by
  rw [← pairRow_eq i hb hm hB hz]
  exact pairRow_tendsto_offDiagonal hac i hb hm hB

/-- Transfer the derivative from every component of a smooth potential
to the weighted particle law, before taking the limit in the scale. -/
theorem pairRow_parts {v : Fin d → Cell d → ℝ}
    {H : Fin d → ℝ × (Fin N → Cell d) → ℝ} (i : Fin N) (hb : Integrable b μ)
    (hk : PeriodicTest k) (hv : ∀ j, PeriodicTest (v j))
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    pairRow μ i b (fun x => k x + ∑ j, cellPartial j (v j) x) =
      pairRow μ i b k - ∑ j, pairRow μ i (H j) (v j) := by
  have hi (l : Fin N) {f : Cell d → ℝ} (hf : PeriodicTest f) :
      Integrable (fun z => b z * f (z.2 i - z.2 l)) μ := by
    obtain ⟨C, hC⟩ := hf.bounded
    exact pair_integrable i l hb hf.1.continuous.measurable hC
  unfold pairRow
  rw [← Finset.sum_div, ← sub_div, Finset.sum_comm (s := univ) (t := univ.erase i),
    ← Finset.sum_sub_distrib]
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun l hl => ?_)
  have hj (j) (_ : j ∈ univ) := hi l ((hv j).partial j)
  simp only [mul_add, Finset.mul_sum]
  rw [integral_add (hi l hk) (integrable_finset_sum _ hj), integral_finset_sum _ hj,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ =>
    hw l (mem_erase.mp hl).1.symm j _ (hv j))

end JabinWang
