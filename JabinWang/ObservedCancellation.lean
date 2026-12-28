import JabinWang.ObservedConvolution
import JabinWang.SobolevAction

/-!
# Divergence and double divergence against the observed score
-/

namespace JabinWang

open MeasureTheory Filter Set
open Finset
open scoped Topology

namespace ScoreObservation

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {d : ℕ} {X : Ω → Cell d} {v : Fin d → Ω → ℝ} {a : Ω → ℝ}
  {Y : Cell d → Cell d} {k b r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K B G c : ℝ}

theorem convolution_weak (h : ScoreObservation ν X v) (hy : Measurable Y)
    (hk : BoundedObservable k) (hr : RelativeFlow.State r g c G) (j : Fin d) :
    convolutionPair ν X Y (v j) k r =
      -convolutionPair ν X Y (fun _ => 1) k (g j) := by
  have h₁ := h.convolution_limit hy (h.integrable j) hk hr.value
  have h₂ := h.convolution_limit hy (integrable_const 1) hk (hr.grad j)
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂.neg
  refine Eventually.of_forall fun n => ?_
  simpa only [hr.toTorusW11.test_grad] using
    h.convolution_parts hy hk (hr.toTorusW11.test n) j

/-- A column cancellation after reversing the roles of the two particles.
The regularized second derivatives disappear before removing the smoothing. -/
theorem convolution_double_smooth (h : ScoreObservation ν X v)
    (hk : KernelSplit κ W U K) (hb : PeriodicTest b) :
    (∑ i, ∑ j, convolutionPair ν X (fun y => -y) (v j) (W i j) (cellPartial i b)) = 0 := by
  have hm (i j) : BoundedObservable (W i j) := ⟨hk.matrix_meas i j,K,hk.matrix_bound i j⟩
  let A (i j : Fin d) (z : Ω) := ∫ y, W i j y *
    cellPartial j (cellPartial i b) (X z + y) ∂torusVolume d
  have hi (i j) : Integrable (A i j) ν := by
    have hh := (hb.partial i).partial j
    have hu := (h.convolution_product (measurable_id.neg : Measurable (fun y : Cell d => -y))
      (integrable_const 1) (hm i j) ⟨hh.1.continuous.measurable,hh.bounded⟩).1
    simpa only [A, one_mul, sub_neg_eq_add] using hu.integral_prod_left
  have hz (z : Ω) : ∑ i, ∑ j, A i j z = 0 := by
    have hx := hk.double _ (hb.shift (X z))
    simp only [cellPartial_shift] at hx
    simp_rw [add_comm _ (X z)] at hx
    exact hx
  have he (i j) := h.convolution_parts (Y := fun y => -y)
    (measurable_id.neg : Measurable (fun y : Cell d => -y)) (hm i j) (hb.partial i) j
  simp only [he,Finset.sum_neg_distrib,neg_eq_zero]
  unfold convolutionPair
  simp only [sub_neg_eq_add,one_mul]
  change (∑ i, ∑ j, ∫ z, A i j z ∂ν) = 0
  have hj (i) := (integral_finset_sum Finset.univ (fun j _ => hi i j)).symm
  simp_rw [hj]
  rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [hz,integral_zero]

theorem convolution_double (h : ScoreObservation ν X v)
    (hk : KernelSplit κ W U K) (hr : RelativeFlow.State r g c G) :
    (∑ i, ∑ j, convolutionPair ν X (fun y => -y) (v j) (W i j) (g i)) = 0 := by
  have he (i j) := h.convolution_limit
    (measurable_id.neg : Measurable (fun y : Cell d => -y))
    (h.integrable j) (k := W i j) ⟨hk.matrix_meas i j,K,hk.matrix_bound i j⟩ (hr.grad i)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => he i j) tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  simpa only [hr.toTorusW11.test_grad] using h.convolution_double_smooth hk (hr.toTorusW11.test n)

end ScoreObservation
end JabinWang
