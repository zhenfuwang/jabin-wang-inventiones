import JabinWang.PartnerDerivative

/-!
# Evaluation of the empirical velocity on a bounded periodic observable
-/

namespace JabinWang

open MeasureTheory Filter Set FirstOrder
open Finset
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {μ : Measure (ℝ × (Fin N → Cell d))} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K B G c : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

namespace FirstOrder.ScoredLaw

theorem displacement_score (h : ScoredLaw μ u e) (hil : i ≠ l) :
    ScoreObservation μ (fun z => z.2 i - z.2 l) (component u e i) := by
  refine ⟨by fun_prop, h.displacement i l hil, ?_, (h.position i).integrable⟩
  intro j ψ hψ
  simpa only [one_mul] using h.joint.relative i l hil j ψ hψ

theorem observed_top (h : ScoredLaw μ u e)
    (hm : Measurable b) (hb : ∀ x, |b x| ≤ B) (i : Fin N) :
    MemLp (fun z => b (z.2 i)) ⊤ μ :=
  memLp_top_of_bound (hm.comp (h.position i).measurable).aestronglyMeasurable B
    (ae_of_all _ fun _ => hb _)

variable [IsProbabilityMeasure μ]

/-- The regularization in the definition of the empirical action
converges for each distinct ordered pair. The weak derivative is
transferred to particle l, with no derivative on b. -/
theorem partner_limit (h : ScoredLaw μ u e) (hil : i ≠ l)
    (hk : KernelSplit κ W U K) (a : Fin d)
    (hm : Measurable b) (hp : ∀ m : Fin d → ℤ, Function.Periodic b (fun k => (m k : ℝ)))
    (hb : ∀ x, |b x| ≤ B) :
    Tendsto (fun n => ∫ z, b (z.2 i) * regularizedAction κ a n (z.2 i - z.2 l) ∂μ)
      atTop (𝓝 ((∫ z, b (z.2 i) * U a (z.2 i - z.2 l) ∂μ) +
        ∑ j, ∫ z, (component u e l j z * b (z.2 i)) * W a j (z.2 i - z.2 l) ∂μ)) := by
  have hs := h.displacement_score hil
  have ht := h.observed_top hm hb i
  have hv := hs.weight_limit (hk.vector_meas a) (hk.vector_bound a) (ht.integrable le_top)
  have hw (j) := hs.weight_limit (hk.matrix_meas a j) (hk.matrix_bound a j)
    (((h.position l).integrable j).mul_of_top_left ht)
  refine (hv.add (tendsto_finset_sum _ fun j _ => hw j)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  have hW (j) := smoothSeq_potential (hk.matrix_meas a j) (hk.matrix_per a j)
    (hk.matrix_bound a j) n
  have hi {f : Cell d → ℝ} (hf : PeriodicTest f) :
      Integrable (fun z => b (z.2 i) * f (z.2 i - z.2 l)) μ :=
    (ht.integrable le_top).mul_of_top_left (hf.memLp_comp μ hs.measurable)
  have hu := hi (smoothSeq_potential (hk.vector_meas a) (hk.vector_per a)
    (hk.vector_bound a) n)
  have hj (j) (_ : j ∈ Finset.univ) := hi ((hW j).partial j)
  simp only [hk.regularized,mul_add,Finset.mul_sum]
  rw [integral_add hu (integrable_finset_sum _ hj),integral_finset_sum _ hj]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => (h.partner hil hm hp hb (hW j) j).symm)

/-- The diagonal is removed before taking the limit. Because the chosen
potentials vanish at the origin, the final formula can sum over all l. -/
theorem partner_action (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (a : Fin d) (i : Fin N) (hm : Measurable b)
    (hp : ∀ m : Fin d → ℤ, Function.Periodic b (fun k => (m k : ℝ)))
    (hb : ∀ x, |b x| ≤ B) :
    particleAction μ κ a i (fun z => b (z.2 i)) =
      (∫ z, b (z.2 i) * particleRow (U a) i z ∂μ) +
        (∑ l, ∑ j, ∫ z, (component u e l j z * b (z.2 i)) * W a j (z.2 i - z.2 l) ∂μ) / N := by
  have ht := (tendsto_finset_sum (Finset.univ.erase i) fun l hl =>
    h.partner_limit (mem_erase.mp hl).1.symm hk a hm hp hb).div_const (N : ℝ)
  refine ht.limUnder_eq.trans ?_
  rw [sum_add_distrib,add_div,← pairRow_eq i ((h.observed_top hm hb i).integrable le_top)
    (hk.vector_meas a) (hk.vector_bound a) (hk.vector_zero a)]
  refine congrArg (_ + ·) (congrArg (· / (N : ℝ)) ?_)
  symm
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp [hk.matrix_zero]

end FirstOrder.ScoredLaw
end JabinWang
