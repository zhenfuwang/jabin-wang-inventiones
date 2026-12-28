import JabinWang.FirstOrderInteraction
import JabinWang.Equation41

/-!
# Absolute interaction control on the original first-order densities
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

theorem Inviscid.W1Reference.interaction_bound (hr : W1Reference r T c B C)
    (hc : 0 < c) (ht : 0 ≤ T) (heq : CompactFluxEquation κ F r e σ T)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hN : 0 < N)
    (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ∀ᵐ t ∂volume.restrict (Icc 0 T), ParticleSection q (densityScore q w) e t)
    (hq : ParticleVersion ρ q T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 ≤ particleEntropy (torusVolume d) (ρ t) (r t) ∧
      |interactionSigned ρ κ r t| ≤ β / 2 * fisherRate ρ w e r t +
        firstOrderCost κ β ((gradientMaximum r T).toReal / c) *
          (particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N) := by
  have hp := SingularFlow.mass hr ht (SingularFlow.interior hr ht heq)
  filter_upwards [hs,hq.agree,hq.slice,hq.fisher_rate w e r,
    hr.spatial,hr.lower,hp,hr.gradientMaximum_bound] with t hx hy hz hf hs' hl hp' hg
  obtain ⟨g,hw,_⟩ := hs'.gradient
  have heq' (j) := SingularFlow.canonical_gradient (r := r) (t := t) hw j
  have hg' := hg.congr (fun j => (heq' j).symm)
  have hi := interaction_w1 hk hd hN hβ he hx hw hc hl hp' hg'
  rw [particleEntropy_congr_law _ hy,hf,← sliceFisher_eq hx.measurable hx.nonneg]
  constructor
  · obtain ⟨v,a,L,hv,_,ha⟩ := hg'.representative hw hc hl hp'
    rw [← particleEntropy_congr_reference _ hv,← (hx.tilted ha hN).2]
    haveI := ha.probability
    exact (hx.tilted ha hN).1.normalizedEntropy_nonneg _
  · unfold interactionSigned interactionVelocity interactionDivergence
    rw [hz,sliceFisher_congr (ae_eq_refl (r t)) heq']
    rwa [← signedInteraction_congr (ae_eq_refl (r t)) heq'] at hi
end JabinWang
