import JabinWang.InviscidBounds
import JabinWang.InviscidHessian

/-!
# Uniform Sobolev and logarithmic Hessian bounds for positive smooth reference solutions
-/

namespace JabinWang

open MeasureTheory Set Filter FirstOrder Inviscid
open scoped ContDiff ENNReal Topology

noncomputable section

variable {d N : ℕ} {T t σ τ c B J M : ℝ} {r v : ℝ → Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Inviscid.Test.uniform_slice {g : ℝ × Cell d → ℝ} (h : Test g) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, W1Slice (fun x => g (t,x)) B B := by
  obtain ⟨B,hb⟩ := h.periodic.boundedOn h.smooth.continuous T
  obtain ⟨C,hC,hc⟩ := Test.family_bound h.derivative T
  refine ⟨max B C, hC.trans (le_max_right _ _), fun t ht => ⟨ae_of_all _ fun x =>
    (hb (t,x) ht).trans (le_max_left _ _), _, (h.slice t).w11, fun j => ae_of_all _ ?_⟩⟩
  intro x
  rw [← h.partial t j]
  exact (hc t ht j x).trans (le_max_right _ _)

/-- Keep any certified lower bound when passing to first-order data. -/
theorem SmoothReference.w1Reference_of_le {b : ℝ}
    (h : SmoothReference r T c) (hT : 0 ≤ T) (hc : b ≤ c) :
    ∃ B, W1Reference r T b B B := by
  have ht : Test (Function.uncurry r) := ⟨h.smooth, fun b z => by
    simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero, h.periodic z.1 b z.2]⟩
  obtain ⟨B,hB,hb⟩ := ht.uniform_slice T
  exact ⟨B, h.smooth.continuous.measurable, h.periodic 0, h.mass 0 (left_mem_Icc.mpr hT),
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ae_of_all _ fun x =>
      hc.trans (h.lower t ht x),
    (ae_restrict_mem measurableSet_Icc).mono hb, hB, hB⟩

theorem SmoothReference.w1Reference (h : SmoothReference r T c) (hT : 0 ≤ T) (hc : 0 ≤ c) :
    ∃ B, W1Reference r T 0 B B :=
  h.w1Reference_of_le hT hc

/-- The constants control every time in the closed interval. Only the values
on that interval need a lower bound for the logarithm. -/
theorem SmoothReference.log_controls (h : SmoothReference r T c) (hc : 0 < c) :
    ∃ J M : ℝ, 0 ≤ J ∧ 0 ≤ M ∧
      ∀ t ∈ Icc 0 T, W1Slice (fun x => Real.log (r t x)) J J ∧ LogHessianSlice (r t) M := by
  have hl := safeLog_test h hc
  obtain ⟨J,hJ,hb⟩ := hl.uniform_slice T
  obtain ⟨A,hA,ha⟩ := Test.family_bound
    (fun k : Fin d × Fin d => (hl.derivative k.1).derivative k.2) T
  let M := ∑ _ : Fin d, ∑ _ : Fin d, A
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨J,M,hJ,hM,fun t ht => ⟨?_,?_⟩⟩
  · rw [← safeLog_eq h hc ht]
    exact hb t ht
  let s := fun j => logScore (r t) j
  let H := fun j i => cellPartial i (s j)
  have hp := log_test (h.slice t) (fun x => hc.trans_le (h.lower t ht x))
  letI : IsProbabilityMeasure (law (r t)) :=
    lawOfDensity_probability (ae_of_all _ fun x => hc.le.trans (h.lower t ht x)) (h.mass t ht)
  refine ⟨s,H,hp.w11,fun j => (hp.partial j).w11, LpGrowth.of_bound ?_ hM ?_⟩
  · exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ =>
      ((hp.partial j).partial i).1.continuous.measurable.abs
  intro x
  rw [abs_of_nonneg (show 0 ≤ hessSize H x by unfold hessSize; positivity)]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have he : (fun y => spacePartial j (safeLog c r) (t,y)) = s j :=
    congrFun (safeLog_grad h hc ht) j
  change |cellPartial i (s j) x| ≤ A
  rw [← he, ← (hl.derivative j).partial t i]
  exact ha t ht (j,i) x

end

end JabinWang
