import JabinWang.ReversedEmpirical

/-!
# The empirical velocity minus its mean-field convolution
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

namespace FirstOrder

variable [IsProbabilityMeasure μ]

namespace ScoredLaw

theorem weighted_velocity (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) (i : Fin N) (a : Fin d) :
    (∫ z, RelativeFlow.score r g a (z.2 i) * kernelConvolution κ a r (z.2 i) ∂μ) =
      (∫ z, RelativeFlow.score r g a (z.2 i) *
        (∫ y, U a (z.2 i - y) ∂law r) ∂μ) +
        ∑ j, ∫ z, columnEntry r g W a j (z.2 i) ∂μ := by
  have ht := (h.observed_top (hr.score_obs a).measurable (hr.score_bound a) i).integrable le_top
  have hi := (h.position i).convolution_integrable ht
    (k := U a) ⟨hk.vector_meas a,K,hk.vector_bound a⟩ hr.value
  have hj (j : Fin d) (_ : j ∈ Finset.univ) := (h.position i).convolution_integrable ht
    (k := W a j) ⟨hk.matrix_meas a j,K,hk.matrix_bound a j⟩ (hr.grad j)
  have he (x : Cell d) := integral_reference_sub (hk.vector_per a) hr.periodic
    (fun y => (hr.pos y).le) hr.continuous.measurable x
  unfold law
  simp_rw [hk.w11_velocity hr.toTorusW11,he,mul_add,Finset.mul_sum,column_entry_eq hk hr]
  rw [integral_add hi (integrable_finset_sum _ hj),integral_finset_sum _ hj]

theorem velocity_row (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) (i : Fin N) (a : Fin d) :
    particleAction μ κ a i (fun z => RelativeFlow.score r g a (z.2 i)) -
      (∫ z, RelativeFlow.score r g a (z.2 i) * kernelConvolution κ a r (z.2 i) ∂μ) =
      (∫ z, RelativeFlow.score r g a (z.2 i) * fluct r (fun x y => U a (x-y)) i z ∂μ) +
        (∑ l, ∑ j, ∫ z, (component u e l j z * RelativeFlow.score r g a (z.2 i)) *
          W a j (z.2 i - z.2 l) ∂μ) / N -
        ∑ j, ∫ z, columnEntry r g W a j (z.2 i) ∂μ := by
  haveI := hr.probability
  have ht := (h.observed_top (hr.score_obs a).measurable (hr.score_bound a) i).integrable le_top
  have hv := (weighted_centered_row (law r) ht (V := fun x y => U a (x-y))
    ((hk.vector_meas a).comp (measurable_fst.sub measurable_snd))
    (fun _ _ => hk.vector_bound _ _) i).2
  rw [h.partner_action hk a i (hr.score_obs a).measurable (hr.periodic_score a) (hr.score_bound a),
    h.weighted_velocity hk hr i a]
  unfold fluct particleRow
  rw [hv]
  ring

theorem velocity_difference (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) :
    velocityDifference μ κ r g =
      ((∑ i, ∑ a, ∫ z, RelativeFlow.score r g a (z.2 i) *
        fluct r (fun x y => U a (x-y)) i z ∂μ) +
       (∑ l, ∑ a, ∑ j, ∫ z, component u e l j z * fluct r (reverseEntry r g W a j) l z ∂μ) -
       ∑ i : Fin N, ∑ a, ∑ j, ∫ z, columnEntry r g W a j (z.2 i) ∂μ) / N := by
  simp only [velocityDifference,h.velocity_row hk hr, Finset.sum_add_distrib,
    Finset.sum_sub_distrib,h.reverse_sum hk hr]

end ScoredLaw

end FirstOrder
end JabinWang
