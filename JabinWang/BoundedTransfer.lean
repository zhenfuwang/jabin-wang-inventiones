import JabinWang.RemainderExpansion

/-!
# Exact empirical decomposition for Lemma 4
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

namespace FirstOrder.ScoredLaw

theorem bounded_velocity (h : ScoredLaw μ u e) (hl : DiagonalDensity κ L B)
    (hr : RelativeFlow.State r g c G) :
    velocityDifference μ κ r g =
      (∑ i, ∑ j, ∫ z, RelativeFlow.score r g j (z.2 i) *
        fluct r (fun x y => L j (x-y)) i z ∂μ) / N := by
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  exact h.density_row hl hr j i
    ((h.observed_top (hr.score_obs j).measurable (hr.score_bound j) i).integrable le_top)

theorem potential_divergence (h : ScoredLaw μ u e)
    (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K)
    (hr : RelativeFlow.State r g c G) :
    divergenceDifference μ κ r =
      -(∑ i, ∑ j, ∫ z, component u e i j z *
        fluct r (fun x y => U j (x-y)) i z ∂μ) / N := by
  unfold divergenceDifference
  rw [← Finset.sum_neg_distrib]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
  have hw (j) (φ) (hφ : PeriodicTest φ) :
      (∫ z, 1 * cellPartial j φ (z.2 i) ∂μ) = -(∫ z, component u e i j z * φ (z.2 i) ∂μ) := by
    simpa only [one_mul] using (h.position i).score j φ hφ
  simpa only [one_mul] using h.potential_row hu hr () i (integrable_const 1)
    (h.position i).integrable (fun l hil j => h.joint.relative i l hil j) hw

end FirstOrder.ScoredLaw

set_option maxHeartbeats 600000 in
/-- The score term uses the bounded potential for the divergence.
Only the solenoidal remainder enters the doubly centered pair term. -/
theorem ParticleSection.bounded_transfer (h : ParticleSection ρ u e s)
    (hr : RelativeFlow.State r g c G) (he : Orthonormal ℝ e)
    (hl : DiagonalDensity κ L B) (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) :
    signedInteraction (particleSlice ρ s) κ r g =
      scoreFluctuation (law r) (density ρ s r) (fun i x => sliceResidual u e r g i (s,x))
        (fun j _ => e j) (fun j x y => U j (x-y)) -
      pairAverage (law r) (density ρ s r) (rowFluctuation (law r) (remainderPair L U r g)) := by
  haveI := hr.probability
  haveI := h.probability
  have hm (j) : Measurable (Function.uncurry fun x y => U j (x-y)) :=
    (hu.measurable () j).comp (measurable_fst.sub measurable_snd)
  have hb (j x y) := hu.entry () j (x-y)
  have hT (i j) := (h.scored.observed_top (hr.score_obs j).measurable
    (hr.score_bound j) i).integrable le_top
  have hU (i j) {f : ℝ × (Fin N → Cell d) → ℝ} (hf : Integrable f (particleSlice ρ s)) :=
    (weighted_centered_row (law r) hf (V := fun x y => U j (x-y)) (hm j) (hb j) i).1
  have hL (i j) := (weighted_centered_row (law r) (hT i j) (V := fun x y => L j (x-y))
    ((hl.density j).measurable.comp (measurable_fst.sub measurable_snd))
    (fun _ _ => hl.entry _ _) i).1
  let a := fun (i : Fin N) (j : Fin d) z =>
    component u e i j z - RelativeFlow.score r g j (z.2 i)
  let p := fun (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) =>
    RelativeFlow.score r g j (z.2 i) * fluct r (fun x y => L j (x-y)) i z -
      RelativeFlow.score r g j (z.2 i) * fluct r (fun x y => U j (x-y)) i z
  have hs := h.score_expansion hr (V := fun j x y => U j (x-y)) (A := fun j _ => e j)
    (a := a) hm hb (sliceResidual_inner he)
    (fun i j => ((h.scored.position i).integrable j).sub (hT i j))
  have hp := h.pair_expansion hr (a := p) (hl.mean_remainder (s := s) hu hr)
    (fun i j => (hL i j).sub (hU i j (hT i j)))
  have heq (i j) :
      (∫ z, a i j z * fluct r (fun x y => U j (x-y)) i z ∂particleSlice ρ s) -
        (∫ z, p i j z ∂particleSlice ρ s) =
      (∫ z, component u e i j z * fluct r (fun x y => U j (x-y)) i z ∂particleSlice ρ s) -
      (∫ z, RelativeFlow.score r g j (z.2 i) *
        fluct r (fun x y => L j (x-y)) i z ∂particleSlice ρ s) := by
    simp only [a,p,sub_mul,fluct]
    rw [integral_sub (hU i j ((h.scored.position i).integrable j)) (hU i j (hT i j)),
      integral_sub (hL i j) (hU i j (hT i j))]
    ring
  rw [signedInteraction,h.scored.bounded_velocity hl hr,h.scored.potential_divergence hu hr,hs,hp,
    ← sub_div,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,heq]
  simp only [sum_sub_distrib]
  ring
end JabinWang
