import JabinWang.Lemma3Sobolev
import JabinWang.SmoothReference
import JabinWang.TorusSlope

/-!
# Smooth tests in the second-order interaction estimate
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

/-- No auxiliary Sobolev bound needs to be supplied for a smooth test. -/
theorem PeriodicTest.spatial_fields (hr : PeriodicTest r) :
    ∃ M, SpatialSobolev r ⟨0,0,fun j => cellPartial j r,cellHessian r⟩ M := by
  obtain ⟨M,hM,hf⟩ := SmoothReference.fields_of_slices (r := fun _ => r) 1
    (hr.1.comp contDiff_snd) (fun _ => hr)
  haveI : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact ⟨by simp [Measure.restrict_eq_zero]⟩
  obtain ⟨s,hs⟩ := hf.exists
  obtain ⟨ha,hb,hc⟩ := hs (((d + 1 : ℕ) : ℝ≥0∞) * 2)
  have hy := ha.at_embedding
  have hz (j) : CellLp (cellPartial j r) M := (hb j).at_embedding
  have ht (k) : CellLp (cellHessian r k) M := (hc k).at_embedding
  refine ⟨M,hy,hz,ht,fun j => (torusPartial_iff hy (hz j)).mp ?_,
    fun k => (torusPartial_iff (hz _) (ht k)).mp ?_⟩
  · exact fun _ hψ => hr.parts hψ j
  · exact fun _ hψ => (hr.partial _).parts hψ _

theorem PeriodicTest.hessian_growth (hr : PeriodicTest r) (hA : 0 ≤ A)
    (hh : ∀ x, hessianLength (cellHessian r) x ≤ A) :
    LpGrowth (torusVolume d) (hessianLength (cellHessian r)) A := by
  refine LpGrowth.of_bound ?_ hA (fun x => ?_)
  · unfold hessianLength
    apply Measurable.sqrt
    apply Finset.measurable_sum
    intro k _
    let j := finProdFinEquiv.symm k
    exact (((hr.partial j.1).partial j.2).1.continuous.measurable.pow_const _)
  · exact (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (hh x)

/-- Lemma 3 with a classical reference, an arbitrary singular force,
and a finite bound on the length of its reference Hessian. -/
theorem lemma3_smooth (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (hr : PeriodicTest r)
    (hc : 0 < c) (hl : ∀ x, c ≤ r x)
    (hp : (∫ x, r x ∂torusVolume d) = 1) (hG : 0 ≤ G)
    (hgrad : ∀ j x, |cellPartial j r x| ≤ G)
    (hA : 0 ≤ A) (hh : ∀ x, hessianLength (cellHessian r) x ≤ A)
    (hk : NegSobolev κ) (hd : KernelDensity (kernelDiv κ) () f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    |signedInteraction (particleSlice ρ s) κ r (fun j => cellPartial j r)| ≤
      β / 4 * sliceFisher ρ u e r (fun j => cellPartial j r) s +
      32 * Real.exp 1 ^ 2 * lemma3Cost d β c G A (frobeniusNegativeNorm κ) B *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  obtain ⟨M,hM⟩ := hr.spatial_fields
  have hh' := hr.hessian_growth hA hh
  have hg (j) : ∀ᵐ x ∂torusVolume d, |cellPartial j r x| ≤ G := ae_of_all _ (hgrad j)
  have hbound := lemma3_sobolev hN hβ he hs hM hc (ae_of_all _ hl) hp hG hg hh' hk hd hb
  exact hbound
end JabinWang
