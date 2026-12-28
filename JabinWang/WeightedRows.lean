import JabinWang.PotentialRows
import JabinWang.DiagonalDensity
import JabinWang.SignedInteraction

/-!
# The fluctuation identity for either kind of distributional row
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
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]
  {a : ℝ × (Fin N → Cell d) → ℝ} {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}
  {ι : Type*} [Fintype ι] {A : CellAction d ι} {V : ι → Fin d → Cell d → ℝ}

/-- A weak identity can be used for the mean term with the same two
weights as for the empirical interaction. -/
theorem ScoreObservation.weighted_mean {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Cell d} {v : Fin d → Ω → ℝ}
    {a H : Ω → ℝ} (h : ScoreObservation ν X v) (ha : Integrable a ν) (hH : Integrable H ν)
    (hk : BoundedObservable b) (hr : RelativeFlow.State r g c G) (j : Fin d)
    (hw : ∀ φ, PeriodicTest φ → (∫ z, a z * cellPartial j φ (X z) ∂ν) =
      -(∫ z, H z * φ (X z) ∂ν)) :
    convolutionPair ν X id a b (g j) = -convolutionPair ν X id H b r := by
  have h₁ := h.convolution_limit measurable_id ha hk (hr.grad j)
  have h₂ := h.convolution_limit measurable_id hH hk hr.value
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂.neg
  refine Eventually.of_forall fun n => ?_
  let f := smoothSeq volume r n
  have hf : PeriodicTest f := hr.toTorusW11.test n
  have hd := hf.partial j
  have hf' : BoundedObservable f := ⟨hf.1.continuous.measurable,hf.bounded⟩
  have hd' : BoundedObservable (cellPartial j f) := ⟨hd.1.continuous.measurable,hd.bounded⟩
  obtain ⟨hi,he⟩ := h.convolution_product measurable_id ha hk hd'
  obtain ⟨hi',he'⟩ := h.convolution_product measurable_id hH hk hf'
  dsimp only
  rw [← hr.toTorusW11.test_grad, he,he',integral_prod_symm _ hi,integral_prod_symm _ hi',
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hx := hw _ (hf.shift (-y))
  rw [cellPartial_shift] at hx
  simp only [← sub_eq_add_neg] at hx
  simp only [id_eq,mul_comm _ (b y),mul_assoc,integral_const_mul,hx,mul_neg]

namespace FirstOrder.ScoredLaw

theorem potential_row (h : ScoredLaw μ u e) (hv : DiagonalPotential A V K)
    (hr : RelativeFlow.State r g c G) (k : ι) (i : Fin N)
    (ha : Integrable a μ) (hH : ∀ j, Integrable (H j) μ)
    (hp : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j a (H j))
    (hw : ∀ j φ, PeriodicTest φ → (∫ z, a z * cellPartial j φ (z.2 i) ∂μ) =
      -(∫ z, H j z * φ (z.2 i) ∂μ)) :
    particleAction μ A k i a - (∫ z, a z * kernelConvolution A k r (z.2 i) ∂μ) =
      -(∑ j, ∫ z, H j z * fluct r (fun x y => V k j (x-y)) i z ∂μ) := by
  haveI := hr.probability
  have hb (j) : BoundedObservable (V k j) := ⟨hv.measurable k j,K,hv.entry k j⟩
  have hi (j) (_ : j ∈ univ) :=
    (h.position i).convolution_integrable ha (hb j) (hr.grad j)
  rw [hv.empirical h.displacement k i ha hH hp]
  simp_rw [hv.convolution hr.toTorusW11,Finset.mul_sum]
  rw [integral_finset_sum _ hi,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have ht := (h.position i).weighted_mean ha (hH j) (hb j) hr j (hw j)
  have he (x : Cell d) := integral_reference_sub (hv.periodic k j) hr.periodic
    (fun y => (hr.pos y).le) hr.continuous.measurable x
  have hf := (weighted_centered_row (law r) (hH j)
    (V := fun x y => V k j (x-y)) ((hv.measurable k j).comp (measurable_fst.sub measurable_snd))
    (fun _ _ => hv.entry _ _ _) i).2
  simp only [ScoreObservation.convolutionPair,id_eq] at ht
  unfold fluct particleRow
  rw [hf,ht]
  unfold law
  simp_rw [he]
  ring

omit [IsProbabilityMeasure μ] in
theorem density_row {L : ι → Cell d → ℝ} (h : ScoredLaw μ u e) (hl : DiagonalDensity A L B)
    (hr : RelativeFlow.State r g c G) (k : ι) (i : Fin N) (ha : Integrable a μ) :
    particleAction μ A k i a - (∫ z, a z * kernelConvolution A k r (z.2 i) ∂μ) =
      ∫ z, a z * fluct r (fun x y => L k (x-y)) i z ∂μ := by
  haveI := hr.probability
  have he (x : Cell d) := integral_reference_sub (hl.density k).periodic hr.periodic
    (fun y => (hr.pos y).le) hr.continuous.measurable x
  have hf := (weighted_centered_row (law r) ha
    (V := fun x y => L k (x-y)) ((hl.density k).measurable.comp (measurable_fst.sub measurable_snd))
    (fun _ _ => hl.entry _ _) i).2
  rw [hl.empirical h.displacement k i ha]
  unfold fluct
  rw [hf]
  unfold law
  simp_rw [he,hl.convolution hr.toTorusW11]
  rfl

end FirstOrder.ScoredLaw
end JabinWang
