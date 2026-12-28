import JabinWang.Lemma4
import JabinWang.SectionRepresentative

/-!
# Lemma 4 on the given Sobolev representatives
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

theorem signedInteraction_congr {f : Fin d → Cell d → ℝ} {v : Cell d → ℝ}
    (hv : v =ᵐ[volume] r) (hf : ∀ j, f j =ᵐ[volume] g j)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (κ : KernelDistribution d) :
    signedInteraction (particleSlice ρ s) κ v f = signedInteraction (particleSlice ρ s) κ r g := by
  rw [signedInteraction,signedInteraction,velocityDifference_congr hv hf,
    divergenceDifference_congr hv]

/-- Lemma 4 with the finite bounds appearing in the displayed coefficient.
A single weak L¹ derivative and its essential Euclidean bound suffice.
All integrals use the given density and derivative, including when these
particular versions are discontinuous on a null set. -/
theorem lemma4_sobolev (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (h : ParticleSection ρ u e s) (hr : TorusW11 r g) (hc : 0 < c)
    (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x) (hp : (∫ x, r x ∂torusVolume d) = 1)
    (hm : GradientSize g M) (hL : BoundedKernelDensity κ L B) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      32 * Real.exp 1 ^ 2 * lemma4Cost d β c M B (frobeniusNegativeNorm (kernelDiv κ)) *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  obtain ⟨v,f,G,hv,hf,hs⟩ := hm.representative hr hc hl hp
  have hi := lemma4 hN hβ he h hs (hm.congr hf) hL
  rwa [signedInteraction_congr hv hf,sliceFisher_congr hv hf,
    particleEntropy_congr_reference _ hv] at hi

/-- The bounded-kernel estimate with the same normalization and the
same derivative versions as in the time-dependent entropy identity. -/
theorem ParticleTestingData.lemma4 {F : Cell d → E} {v : ℝ → Cell d → ℝ}
    (h : ParticleTestingData ρ w e F T) (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (ha : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s) ≠ ∞)
    (hc : 0 < c) (hL : BoundedKernelDensity κ L B)
    (hv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), TorusW11 (v s) (canonicalGrad v s) ∧
      (∀ᵐ x ∂torusVolume d, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1 ∧
      GradientSize (canonicalGrad v s) M) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      |interactionSigned ρ κ v s| ≤ β / 4 * fisherRate ρ w e v s +
        32 * Real.exp 1 ^ 2 * lemma4Cost d β c M B (frobeniusNegativeNorm (kernelDiv κ)) *
          (particleEntropy (torusVolume d) (ρ s) (v s) + 1 / N) := by
  filter_upwards [h.sections he ha,hv] with s hs ht
  rw [← sliceFisher_eq hs.measurable hs.nonneg]
  exact lemma4_sobolev hN hβ he hs ht.1 hc ht.2.1 ht.2.2.1 ht.2.2.2 hL
end JabinWang
