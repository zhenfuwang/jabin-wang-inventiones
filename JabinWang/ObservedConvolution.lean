import JabinWang.PartnerAction
import JabinWang.RelativeSlice

/-!
# Testing bounded convolutions on an observed position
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

/-- Use the same convolution notation for a reflected or translated
density. A second derivative is only needed for smooth approximants. -/
noncomputable def convolutionPair (ν : Measure Ω) (X : Ω → Cell d)
    (Y : Cell d → Cell d) (a : Ω → ℝ) (k b : Cell d → ℝ) :=
  ∫ z, a z * (∫ y, k y * b (X z - Y y) ∂torusVolume d) ∂ν

theorem convolution_product (h : ScoreObservation ν X v) (hy : Measurable Y)
    (ha : Integrable a ν) (hk : BoundedObservable k) (hb : BoundedObservable b) :
    let f := fun z : Ω × Cell d => (a z.1 * k z.2) * b (X z.1 - Y z.2)
    Integrable f (ν.prod (torusVolume d)) ∧
      convolutionPair ν X Y a k b = ∫ z, f z ∂ν.prod (torusVolume d) := by
  intro f
  have hA := ha.mul_prod (hk.integrable (μ := torusVolume d))
  obtain ⟨L,hL⟩ := hb.bounded
  have hm := (h.measurable.comp (measurable_fst (β := Cell d))).sub (hy.comp measurable_snd)
  have hi : Integrable f (ν.prod (torusVolume d)) :=
    hA.mul_of_top_left (memLp_top_of_bound (hb.measurable.comp hm).aestronglyMeasurable L
      (ae_of_all _ fun _ => hL _))
  refine ⟨hi,?_⟩
  rw [integral_prod f hi]
  simp only [f,convolutionPair,mul_assoc,integral_const_mul]

theorem convolution_limit (h : ScoreObservation ν X v) (hy : Measurable Y)
    (ha : Integrable a ν) (hk : BoundedObservable k) (hb : BoundedObservable b) :
    Tendsto (fun n => convolutionPair ν X Y a k (smoothSeq volume b n)) atTop
      (𝓝 (convolutionPair ν X Y a k b)) := by
  obtain ⟨L,hL⟩ := hb.bounded
  have hi : LocallyIntegrable b volume :=
    (locallyIntegrable_const L).mono hb.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => (hL x).trans (Real.le_norm_self _))
  have hs (n) : BoundedObservable (smoothSeq volume b n) :=
    ⟨(smoothSeq_smooth hi n).continuous.measurable, L,smoothSeq_bound hL n⟩
  have hh := ha.mul_prod (hk.integrable (μ := torusVolume d))
  simp_rw [(h.convolution_product hy ha hk hb).2,
    fun n => (h.convolution_product hy ha hk (hs n)).2]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (h.convolution_product hy ha hk (hs n)).1.aestronglyMeasurable)
    (hh.norm.mul_const L) (fun n => ae_of_all _ fun z => ?_) ?_
  · dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothSeq_bound hL n _) (norm_nonneg _)
  filter_upwards [h.displacement (ν := torusVolume d) hy (smoothSeq_ae hi)] with z hz
  exact hz.const_mul _

theorem convolution_parts (h : ScoreObservation ν X v) (hy : Measurable Y)
    (hk : BoundedObservable k) (hb : PeriodicTest b) (j : Fin d) :
    convolutionPair ν X Y (v j) k b =
      -convolutionPair ν X Y (fun _ => 1) k (cellPartial j b) := by
  have hb' : BoundedObservable b := ⟨hb.1.continuous.measurable,hb.bounded⟩
  have hd : BoundedObservable (cellPartial j b) :=
    ⟨(hb.partial j).1.continuous.measurable,(hb.partial j).bounded⟩
  obtain ⟨hi,he⟩ := h.convolution_product hy (h.integrable j) hk hb'
  obtain ⟨hi',he'⟩ := h.convolution_product hy (integrable_const 1) hk hd
  rw [he,he',integral_prod_symm _ hi,integral_prod_symm _ hi',← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hx := h.score j _ (hb.shift (-Y y))
  rw [cellPartial_shift] at hx
  simp only [← sub_eq_add_neg] at hx
  simp only [one_mul,mul_comm _ (k y),mul_assoc,integral_const_mul,hx,mul_neg,neg_neg]

end ScoreObservation
end JabinWang
