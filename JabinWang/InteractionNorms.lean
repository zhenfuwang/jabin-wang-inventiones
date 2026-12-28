import JabinWang.EssentialLength

/-!
# Lemmas 3 and 4 with intrinsic coefficients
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

/-- Lemma 3 at the essential lower bound, using the supremum over real
exponents and the two actual essential suprema. The W²,ᵖ exponent d+1
already gives the first derivative bound. -/
theorem lemma3_norm (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (h : SpatialSobolev r D M)
    (hn : ∀ᵐ x ∂torusVolume d, 0 ≤ r x) (hc : 0 < essInf r (torusVolume d))
    (hp : (∫ x, r x ∂torusVolume d) = 1)
    (ha : lpRate (torusVolume d) (hessianLength D.hess) < ⊤)
    (hk : NegSobolev κ) (hd : KernelDensity (kernelDiv κ) () f)
    (hb : MemLp f ∞ (torusVolume d)) :
    |signedInteraction (particleSlice ρ s) κ r D.grad| ≤
      β / 4 * sliceFisher ρ u e r D.grad s +
      32 * Real.exp 1 ^ 2 * lemma3Cost d β (essInf r (torusVolume d)) (vectorSup D.grad)
        (lpRate (torusVolume d) (hessianLength D.hess)).toReal
        (frobeniusNegativeNorm κ) (divergenceSize f) *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  have hg := gradientSize_of_mem h.vector_mem
  exact lemma3_sobolev hN hβ he hs h hc (ae_essInf_le ⟨0,hn⟩) hp hg.nonneg
    hg.entry (h.hessian_growth ha) hk hd (scalar_essential_bound hb)

/-- Lemma 4 with the L∞ norms of the Euclidean lengths of the density
gradient and the velocity. The only norm of the distributional
divergence is the infimum over its bounded potentials. -/
theorem lemma4_norm (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (h : TorusW11 r g)
    (hn : ∀ᵐ x ∂torusVolume d, 0 ≤ r x) (hc : 0 < essInf r (torusVolume d))
    (hp : (∫ x, r x ∂torusVolume d) = 1)
    (hg : MemLp (vectorLength g) ∞ (torusVolume d))
    (hd : ∀ j, KernelDensity κ j (L j)) (hb : MemLp (vectorLength L) ∞ (torusVolume d)) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      32 * Real.exp 1 ^ 2 * lemma4Cost d β (essInf r (torusVolume d))
        (vectorSup g) (vectorSup L) (frobeniusNegativeNorm (kernelDiv κ)) *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) :=
  lemma4_sobolev hN hβ he hs h hc (ae_essInf_le ⟨0,hn⟩) hp
    (gradientSize_of_mem hg) (BoundedKernelDensity.of_mem hd hb)
end JabinWang
