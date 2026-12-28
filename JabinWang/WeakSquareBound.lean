import JabinWang.HilbertCluster

/-!
# Euclidean length bounds survive weak limits of all components
-/

namespace JabinWang

open MeasureTheory Filter Finset
open scoped RealInnerProductSpace Topology ENNReal

variable {X ι α : Type*} [MeasurableSpace X] {m : Measure X}
  {U : Ultrafilter α} {C : ℝ}

variable [Fintype ι] [IsFiniteMeasure m]
  {f : α → ι → X → ℝ} {v : ι → X → ℝ} {b : α → ℝ}

/-- Compare with the limiting vector on each measurable set.
The variation of the length bound is allowed to tend to zero. -/
theorem weak_square_bound (U : Ultrafilter α)
    (hv : ∀ j, MemLp (v j) 2 m) (hf : ∀ i j, MemLp (f i j) 2 m)
    (hlim : ∀ j p, MemLp p 2 m →
      Tendsto (fun i => ∫ x, f i j x * p x ∂m) (U : Filter α) (𝓝 (∫ x, v j x * p x ∂m)))
    (hb : ∀ i, ∀ᵐ x ∂m, ∑ j, f i j x ^ 2 ≤ b i ^ 2)
    (ht : Tendsto b (U : Filter α) (𝓝 C)) :
    ∀ᵐ x ∂m, ∑ j, v j x ^ 2 ≤ C ^ 2 := by
  have hg : Integrable (fun x => ∑ j, v j x ^ 2) m :=
    integrable_finset_sum _ fun j _ => (hv j).integrable_sq
  refine ae_le_of_forall_setIntegral_le hg (integrable_const _) fun S hS _ => ?_
  have ha (j) : Tendsto (fun i => ∫ x in S, f i j x * v j x ∂m) (U : Filter α)
      (𝓝 (∫ x in S, v j x ^ 2 ∂m)) := by
    have hh := hlim j _ ((hv j).indicator hS)
    simpa only [← Set.indicator_mul_right,integral_indicator hS,sq] using hh
  let M := ∫ x in S, ∑ j, v j x ^ 2 ∂m
  have hm : Tendsto (fun i => ∫ x in S, ∑ j, f i j x * v j x ∂m)
      (U : Filter α) (𝓝 M) := by
    unfold M
    rw [integral_finset_sum _ fun j _ => (hv j).integrable_sq.integrableOn]
    refine (tendsto_finset_sum _ fun j _ => ha j).congr' (Eventually.of_forall fun i => ?_)
    exact (integral_finset_sum _ fun j _ =>
      ((hf i j).integrable_mul (hv j)).integrableOn).symm
  have ht' : Tendsto (fun i => ∫ _x in S, b i ^ 2 ∂m) (U : Filter α)
      (𝓝 (∫ _x in S, C ^ 2 ∂m)) := by
    simpa only [setIntegral_const,smul_eq_mul] using (ht.pow 2).const_mul (m.real S)
  refine le_trans (b := 2 * M - M) (by unfold M; linarith) ?_
  refine le_of_tendsto_of_tendsto' ((hm.const_mul 2).sub tendsto_const_nhds) ht' fun i => ?_
  have hi : Integrable (fun x => ∑ j, f i j x * v j x) m :=
    integrable_finset_sum _ fun j _ => (hf i j).integrable_mul (hv j)
  unfold M
  rw [← integral_const_mul,← integral_sub (hi.integrableOn.const_mul _) hg.integrableOn]
  refine integral_mono_ae ((hi.integrableOn.const_mul _).sub hg.integrableOn)
    (integrable_const _) ?_
  filter_upwards [ae_restrict_of_ae (hb i)] with x hx
  refine le_trans ?_ hx
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (f i j x - v j x)]
end JabinWang
