import JabinWang.ReferenceColumn
import JabinWang.SliceAverages

/-!
# The two signed terms in Lemmas 2 to 4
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

/-- Empirical velocity minus its convolution, tested by the reference
log gradient. The empirical row already includes the factor 1/N. -/
noncomputable def velocityDifference (μ : Measure (ℝ × (Fin N → Cell d)))
    (κ : KernelDistribution d) (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ a, (particleAction μ κ a i
      (fun z => RelativeFlow.score r g a (z.2 i)) -
    ∫ z, RelativeFlow.score r g a (z.2 i) * kernelConvolution κ a r (z.2 i) ∂μ)) / N

/-- Empirical divergence minus its convolution. Both terms are defined
using the distributions, independently of a choice of potentials. -/
noncomputable def divergenceDifference (μ : Measure (ℝ × (Fin N → Cell d)))
    (κ : KernelDistribution d) (r : Cell d → ℝ) : ℝ :=
  (∑ i : Fin N, (particleAction μ (kernelDiv κ) () i (fun _ => 1) -
    ∫ z, kernelConvolution (kernelDiv κ) () r (z.2 i) ∂μ)) / N

noncomputable def signedInteraction (μ : Measure (ℝ × (Fin N → Cell d)))
    (κ : KernelDistribution d) (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ) : ℝ :=
  -velocityDifference μ κ r g - divergenceDifference μ κ r

theorem ScoreObservation.convolution_integrable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Cell d} {v : Fin d → Ω → ℝ}
    (h : ScoreObservation ν X v) {a : Ω → ℝ} (ha : Integrable a ν)
    {k : Cell d → ℝ} (hk : BoundedObservable k) (hb : BoundedObservable b) :
    Integrable (fun z => a z * (∫ y, k y * b (X z - y) ∂torusVolume d)) ν := by
  have hu := (h.convolution_product measurable_id ha hk hb).1.integral_prod_left
  simpa only [id_eq,mul_assoc,integral_const_mul] using hu

namespace FirstOrder.ScoredLaw

variable [IsProbabilityMeasure μ]

theorem mean_divergence (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) (i : Fin N) :
    (∫ z, kernelConvolution (kernelDiv κ) () r (z.2 i) ∂μ) =
      -(∑ j, ∫ z, component u e i j z *
        (∫ y, U j (z.2 i - y) ∂law r) ∂μ) := by
  have hb (j) : BoundedObservable (U j) := ⟨hk.vector_meas j,K,hk.vector_bound j⟩
  have hi (j) : Integrable
      (fun z => ∫ y, U j y * g j (z.2 i - y) ∂torusVolume d) μ := by
    simpa only [one_mul] using (h.position i).convolution_integrable
      (integrable_const 1) (hb j) (hr.grad j)
  simp_rw [hk.w11_divergence hr.toTorusW11]
  rw [integral_finset_sum _ (fun j _ => hi j),← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have ht := (h.position i).convolution_weak measurable_id (hb j) hr j
  have he (x : Cell d) := integral_reference_sub (hk.vector_per j) hr.periodic
    (fun y => (hr.pos y).le) hr.continuous.measurable x
  simp only [ScoreObservation.convolutionPair,id_eq,one_mul] at ht
  unfold law
  simp_rw [he]
  rw [ht,neg_neg]

theorem divergence_difference (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) :
    divergenceDifference μ κ r =
      -(∑ i, ∑ j, ∫ z, component u e i j z *
        fluct r (fun x y => U j (x-y)) i z ∂μ) / N := by
  haveI := hr.probability
  unfold divergenceDifference
  rw [← Finset.sum_neg_distrib]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
  have hu (j) := (h.position i).integrable j
  rw [hk.divAction_eq h.displacement i (integrable_const 1) hu
    (fun l hil j => h.joint.relative i l hil j),h.mean_divergence hk hr i,
    neg_sub_neg,← neg_sub,← sum_sub_distrib]
  refine congrArg Neg.neg (sum_congr rfl fun j _ => ?_)
  exact (weighted_centered_row (law r) (hu j)
    (V := fun x y => U j (x-y)) ((hk.vector_meas j).comp (measurable_fst.sub measurable_snd))
    (fun _ _ => hk.vector_bound _ _) i).2.symm

end FirstOrder.ScoredLaw
end JabinWang
