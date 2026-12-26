import JabinWang.IteratedApproximation
import JabinWang.TimeAverage

/-!
# Convergence of averaged gradients and traces

The gradients are uniformly bounded before and after smoothing. An
integrable drift therefore suffices to pass to the limit in their pairing.
At fixed times continuity gives convergence for every finite trace measure.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (ℝ × Cell d)} [IsFiniteMeasure μ] {h : ℕ → ℝ}
  {g : Fin d → ℝ × Cell d → ℝ} {B : ℝ} {V : ℝ × Cell d → E}

private theorem paired_gradient_limit {u : Fin d → ℕ → ℝ × Cell d → ℝ}
    (hm : ∀ j n, Measurable (u j n)) (hb : ∀ j n z, ‖u j n z‖ ≤ B)
    (ht : ∀ j, ∀ᵐ z ∂μ, Tendsto (fun n => u j n z) atTop (𝓝 (g j z)))
    (e : Fin d → E) (hV : Integrable V μ) :
    LpApproximation μ 2 (fun n z => ∑ j, u j n z • e j) (fun z => ∑ j, g j z • e j) ∧
    LpApproximation μ 1 (fun n z => ⟪V z, ∑ j, u j n z • e j⟫)
      (fun z => ⟪V z, ∑ j, g j z • e j⟫) := by
  have hu (j : Fin d) : LpApproximation μ 2 (u j) (g j) :=
    .of_dominated (by norm_num) (by norm_num) (fun n => (hm j n).aestronglyMeasurable)
      (memLp_const B) (fun n => ae_of_all _ (hb j n)) (ht j)
  have hg := LpApproximation.sum_smul e hu
  let C := ∑ j, B * ‖e j‖
  have hbound (n : ℕ) (z : ℝ × Cell d) : ‖∑ j, u j n z • e j‖ ≤ C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb j n z) (norm_nonneg _)
  refine ⟨hg, .of_dominated one_ne_zero (by simp)
    (fun n => hV.aestronglyMeasurable.inner (hg.terms n).1)
    (memLp_one_iff_integrable.mpr (hV.norm.mul_const C)) ?_ ?_⟩
  · exact fun n => ae_of_all _ fun z => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hbound n z) (norm_nonneg _))
  · filter_upwards [ae_all_iff.mpr ht] with z hz
    exact tendsto_const_nhds.inner (tendsto_finset_sum _ fun j _ =>
      (hz j).smul tendsto_const_nhds)

/-- Both the gradient and its pairing with an integrable velocity converge
under the same two consecutive regularizations. -/
theorem iterated_gradient (hac : μ ≪ cellTimeVolume d) (hh : ∀ n, h n ∈ Ioc 0 1)
    (htend : Tendsto h atTop (𝓝 0)) (hg : ∀ j, Measurable (g j))
    (hb : ∀ j z, ‖g j z‖ ≤ B) (e : Fin d → E) (hV : Integrable V μ) :
    IteratedApproximation μ 2
      (fun n m z => ∑ j, smoothSeq (cellTimeVolume d) (timeAverage (h n) (g j)) m z • e j)
      (fun z => ∑ j, g j z • e j) ∧
    IteratedApproximation μ 1
      (fun n m z => ⟪V z, ∑ j, smoothSeq (cellTimeVolume d)
        (timeAverage (h n) (g j)) m z • e j⟫)
      (fun z => ⟪V z, ∑ j, g j z • e j⟫) := by
  let u := fun (j : Fin d) (n : ℕ) => timeAverage (h n) (g j)
  have ht : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun n => (hh n).1⟩
  have hi (j) : LocallyIntegrable (g j) (cellTimeVolume d) := by
    refine (locallyIntegrable_const B).mono (hg j).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    exact (hb j z).trans (le_abs_self _)
  have hu (j n) : LocallyIntegrable (u j n) (cellTimeVolume d) :=
    timeAverage_locallyIntegrable (hg j) (hi j) (hh n).1
  have hbu (j n z) : ‖u j n z‖ ≤ B := timeAverage_bound (hb j) (hh n).1 z
  have h₁ := paired_gradient_limit (u := u) (g := g)
    (fun j n => timeAverage_measurable (hg j) (h n)) hbu
    (fun j => hac.ae_le ((timeAverage_ae (hg j) (hi j)).mono fun _ hz => hz.comp ht)) e hV
  have h₂ (n : ℕ) := paired_gradient_limit
    (u := fun j => smoothSeq (cellTimeVolume d) (u j n)) (g := fun j => u j n)
    (fun j m => (smoothSeq_smooth (hu j n) m).continuous.measurable)
    (fun j => smoothSeq_bound (hbu j n)) (fun j => hac.ae_le (smoothSeq_ae (hu j n))) e hV
  exact ⟨⟨_, h₁.1, fun n => (h₂ n).1⟩, ⟨_, h₁.2, fun n => (h₂ n).2⟩⟩

/-- The trace measure need not be absolutely continuous with respect to
the ambient volume, since both regularizations converge pointwise here. -/
theorem iterated_trace {ν : Measure (Cell d)} [IsFiniteMeasure ν] {f : ℝ × Cell d → ℝ}
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0))
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ B) (q : ℝ) :
    IteratedApproximation ν 1
      (fun n m x => smoothSeq (cellTimeVolume d) (timeAverage (h n) f) m (q, x))
      (fun x => f (q, x)) := by
  have ht : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun n => (hh n).1⟩
  have hq : Continuous (fun x : Cell d => (q, x)) := continuous_const.prodMk continuous_id
  refine ⟨fun n x => timeAverage (h n) f (q, x), ?_, fun n =>
    smoothSeq_trace hq (timeAverage_continuous hf _) (timeAverage_bound hb (hh n).1)⟩
  exact .of_dominated one_ne_zero (by simp)
    (fun n => ((timeAverage_continuous hf (h n)).comp hq).aestronglyMeasurable)
    (memLp_const B) (fun n => ae_of_all _ fun x => timeAverage_bound hb (hh n).1 (q, x))
    (ae_of_all _ fun x => (timeAverage_tendsto hf (q, x)).comp ht)

end JabinWang
