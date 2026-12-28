import JabinWang.CurvatureRates
import JabinWang.VectorGradient
import JabinWang.SplitInteraction
import JabinWang.Lemma2

/-!
# The split bound along the two given weak solutions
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
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

open Set (Icc)
open Inviscid RoughReference
variable {v p : ℝ → Cell d → ℝ} {F : Cell d → E} {σ τ R H : ℝ}

theorem EndpointSolution.sections (e : OrthonormalBasis (Fin d) ℝ E)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (ht : 0 < T) (hτ : 0 < τ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ParticleSection q (densityScore q w) e t := by
  have hinit := h.version.initial_absolute.symm.trans_ne h0
  have htst := (h.solution.interior ht hτ e hk hd hF hinit).testing
  refine htst.sections e.orthonormal ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t htime
  exact (absoluteKL_formula (ae_of_all _ (h.solution.nonneg t))
    (h.solution.mass t htime)).1.mpr (h.solution.finiteAt hinit t htime).entropy

/-- The input density may have arbitrary versions on exceptional
times. The fixed-time estimate is first obtained for the selected
law, then transported to both original representatives. -/
theorem KernelSplit.slab_bound (h : KernelSplit κ W U K) (hk : 0 ≤ K)
    (hu : BoundedKernelDensity (functionKernel U) U B)
    (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ∀ᵐ t ∂volume.restrict (Icc 0 T), ParticleSection q (densityScore q w) e t)
    (hq : ParticleVersion ρ q T) (hr : TorusReferenceData v T c)
    (hc : 0 < c) (ht : 0 ≤ T) (heq : CompactFluxEquation κ F v e σ T)
    (ha : curvatureRate v T ≠ ⊤) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 ≤ particleEntropy (torusVolume d) (ρ t) (v t) ∧
      |interactionSigned ρ κ v t| ≤ β / 2 * fisherRate ρ w e v t +
        splitCost κ U β c (gradientMaximum v T).toReal (curvatureRate v T).toReal B *
        (particleEntropy (torusVolume d) (ρ t) (v t) + 1 / N) := by
  obtain ⟨M,_,hM⟩ := hr.spatial
  obtain ⟨G,hg⟩ := SingularFlow.first_order hr
  have hp := SingularFlow.mass hg ht (SingularFlow.interior hg ht heq)
  filter_upwards [hs,hq.agree,hq.slice,hq.fisher_rate w e v,hM,hr.lower,hp,
    hg.gradientMaximum_bound,curvatureRate_growth hr.measurable ha] with
    t hx hy hz hf hr' hl hp' hg' hh
  obtain ⟨D,hD⟩ := torusSobolev_iff.mp hr'
  have hd' := hD.canonical 0 0
  have hi := h.interaction_bound hk hu hN hβ he hx hd' hc hl hp' hg' hh
  rw [particleEntropy_congr_law _ hy,hf,← sliceFisher_eq hx.measurable hx.nonneg]
  constructor
  · obtain ⟨r,a,L,hr,_,ha⟩ := hg'.representative hd'.w11 hc hl hp'
    rw [← particleEntropy_congr_reference _ hr,← (hx.tilted ha hN).2]
    haveI := ha.probability
    exact (hx.tilted ha hN).1.normalizedEntropy_nonneg _
  · unfold interactionSigned interactionVelocity interactionDivergence
    rw [hz]
    exact hi
end JabinWang
