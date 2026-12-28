import JabinWang.CurvatureCancellation
import JabinWang.SectionEstimate

/-!
# The centered curvature pair under the correlated particle law
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

namespace FirstOrder.Slice

theorem curvature_tensor (h : Slice D r c G)
    (hw : DiagonalPotential κ W K) (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) :
    rowFluctuation (law r) (curvaturePair D r W f) =
      tensorKernel (law r) (translatedMatrix W) (ratio D r) (fun x y => f (x-y)) := by
  haveI := h.probability
  funext x y
  have hi (k) (_ : k ∈ univ) : Integrable
      (fun y => translatedMatrix W k x y * ratio D r k x) (law r) := by
    have hv : Integrable (translatedMatrix W k x) (law r) :=
      Integrable.of_bound (translatedMatrix_measurable hw.measurable k).of_uncurry_left.aestronglyMeasurable
        K (ae_of_all _ fun _ => translatedMatrix_bound hw.entry _ _ _)
    exact hv.mul_const _
  have hf : Integrable (fun y => f (x-y)) (law r) :=
    Integrable.of_bound ((hd.density ()).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable B (ae_of_all _ fun _ => hd.entry () _)
  simp only [rowFluctuation,curvaturePair,tensorKernel]
  rw [integral_sub (integrable_finset_sum univ hi) hf,integral_finset_sum univ hi]
  simp only [sub_mul,sum_sub_distrib,integral_mul_const]
  ring

theorem curvature_mean (h : Slice D r c G)
    (hw : DiagonalPotential κ W K) (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B)
    (x : Fin N → Cell d) :
    meanInteraction (rowFluctuation (law r) (curvaturePair D r W f)) x =
      (∑ i, ∑ k, ratio D r k (x i) * fluct r (translatedMatrix W k) i (s,x)) -
        ∑ i, fluct r (fun x y => f (x-y)) i (s,x) := by
  rw [h.curvature_tensor hw hd]
  simp only [meanInteraction,pairSum,tensorKernel,fluct,empiricalRowMean,sum_sub_distrib,sub_div]
  congr 1
  · rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul,← mul_div_assoc,mul_comm]
  · rw [sum_div]

theorem divergence_function (h : Slice D r c G) (hs : ScoredLaw μ u e)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) :
    divergenceDifference μ κ r =
      (∑ i, ∫ z, fluct r (fun x y => f (x-y)) i z ∂μ) / N := by
  obtain ⟨A,hr⟩ := h.state
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
  simpa only [one_mul] using hs.density_row hd hr () i (integrable_const 1)

theorem curvature_pair (h : Slice D r c G) (hs : ParticleSection ρ u e s)
    (hw : DiagonalPotential κ W K) (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) :
    pairAverage (law r) (density ρ s r) (rowFluctuation (law r) (curvaturePair D r W f)) =
      (∑ i, ∑ k, ∫ z, ratio D r k (z.2 i) *
        fluct r (translatedMatrix W k) i z ∂particleSlice ρ s) / N -
      divergenceDifference (particleSlice ρ s) κ r := by
  haveI := h.probability
  haveI := hs.probability
  obtain ⟨A,hr⟩ := h.state
  let a (i : Fin N) (k) (z : ℝ × (Fin N → Cell d)) :=
    ratio D r k (z.2 i) * fluct r (translatedMatrix W k) i z
  let b (i : Fin N) := fluct r (fun x y => f (x-y)) i
  have hi (i k) (_ : k ∈ univ) : Integrable (a i k) (particleSlice ρ s) :=
    (weighted_centered_row (law r) (h.ratio_integrable (hs.scored.position i) k)
      (translatedMatrix_measurable hw.measurable k) (translatedMatrix_bound hw.entry k) i).1
  have ha (i) (_ : i ∈ univ) := integrable_finset_sum univ (hi i)
  have hb (i) (_ : i ∈ univ) : Integrable (b i) (particleSlice ρ s) := by
    simpa only [one_mul] using (weighted_centered_row (law r)
      (integrable_const (μ := particleSlice ρ s) (1:ℝ)) (V := fun x y => f (x-y))
      ((hd.density ()).measurable.comp (measurable_fst.sub measurable_snd))
        (fun _ _ => hd.entry () _) i).1
  unfold pairAverage
  simp_rw [h.curvature_mean (s := s) hw hd]
  rw [(hs.change hr (fun z => (∑ i, ∑ k, a i k z) - ∑ i, b i z)).1,
    integral_sub (integrable_finset_sum univ ha) (integrable_finset_sum univ hb),
    integral_finset_sum univ ha,integral_finset_sum univ hb,sub_div,h.divergence_function hs.scored hd]
  simp_rw [fun i => integral_finset_sum univ (hi i)]
  rfl

end FirstOrder.Slice
end JabinWang
