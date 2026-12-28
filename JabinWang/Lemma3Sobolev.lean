import JabinWang.CurvatureSlice
import JabinWang.Lemma4Sobolev

/-!
# Lemma 3 on the prescribed weak derivatives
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

/-- The sufficient spatial exponent is d+1. The Hessian growth bound
supplies every higher moment needed for the particle testing argument. -/
theorem lemma3_sobolev (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (h : SpatialSobolev r D M)
    (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x)
    (hp : (∫ x, r x ∂torusVolume d) = 1) (hG : 0 ≤ G)
    (hgrad : ∀ j, ∀ᵐ x ∂torusVolume d, |D.grad j x| ≤ G)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A)
    (hk : NegSobolev κ) (hd : KernelDensity (kernelDiv κ) () f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    |signedInteraction (particleSlice ρ s) κ r D.grad| ≤
      β / 4 * sliceFisher ρ u e r D.grad s +
      32 * Real.exp 1 ^ 2 * lemma3Cost d β c G A (frobeniusNegativeNorm κ) B *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  obtain ⟨v,Q,hv,hq,hh,ht⟩ := h.curvature_slice hc hl hp hG hgrad hg
  have hg' : LpGrowth (torusVolume d) (hessianLength Q.hess) A := hh.symm ▸ hg
  have hi := lemma3 hN hβ he hs ht hg' hk hd hb
  rwa [signedInteraction_congr hv hq,sliceFisher_congr hv hq,
    particleEntropy_congr_reference _ hv] at hi

/-- The gradient bound can also be inferred by spatial embedding.
The exponent and Sobolev norm are inputs on a single torus slice,
with no choice of classical representatives. -/
theorem lemma3_torus {v : ℝ → Cell d → ℝ}
    (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (h : TorusSobolev (v s) M)
    (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ v s x)
    (hp : (∫ x, v s x ∂torusVolume d) = 1)
    (hg : LpGrowth (torusVolume d) (hessianLength (canonicalHess v s)) A)
    (hk : NegSobolev κ) (hd : KernelDensity (kernelDiv κ) () f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    |interactionSigned ρ κ v s| ≤
      β / 4 * sliceFisher ρ u e (v s) (canonicalGrad v s) s +
      32 * Real.exp 1 ^ 2 * lemma3Cost d β c (sobolevGradientBound d M) A
        (frobeniusNegativeNorm κ) B *
        (particleEntropy (torusVolume d) (ρ s) (v s) + 1 / N) := by
  obtain ⟨D,hD⟩ := torusSobolev_iff.mp h
  have ht := hD.canonical 0 0
  have hbound (j : Fin d) : ∀ᵐ x ∂torusVolume d, |canonicalGrad v s j x| ≤
      sobolevGradientBound d M := by
    exact ae_restrict_of_ae (ht.gradient j)
  have hest := lemma3_sobolev hN hβ he hs ht hc hl hp (sobolevGradientBound_nonneg d M)
    hbound hg hk hd hb
  exact hest

theorem ParticleTestingData.lemma3 {F : Cell d → E} {v : ℝ → Cell d → ℝ}
    (h : ParticleTestingData ρ w e F T) (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (ha : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s) ≠ ∞)
    (hc : 0 < c) (hk : NegSobolev κ) (hd : KernelDensity (kernelDiv κ) () f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B)
    (hv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), TorusSobolev (v s) M ∧
      (∀ᵐ x ∂torusVolume d, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1 ∧
      LpGrowth (torusVolume d) (hessianLength (canonicalHess v s)) A) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      |interactionSigned ρ κ v s| ≤ β / 4 * fisherRate ρ w e v s +
        32 * Real.exp 1 ^ 2 * lemma3Cost d β c (sobolevGradientBound d M) A
          (frobeniusNegativeNorm κ) B *
          (particleEntropy (torusVolume d) (ρ s) (v s) + 1 / N) := by
  filter_upwards [h.sections he ha,hv] with s hs ht
  rw [← sliceFisher_eq hs.measurable hs.nonneg]
  exact lemma3_torus hN hβ he hs ht.1 hc ht.2.1 ht.2.2.1 ht.2.2.2 hk hd hb
end JabinWang
