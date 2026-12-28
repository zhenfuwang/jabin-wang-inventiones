import JabinWang.SignedVectorRows
import JabinWang.SignedDecomposition
import JabinWang.KernelSplitDivergence

/-!
# An absolute estimate using only first derivatives of the reference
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

variable {k : Fin (d*d)}

/-- A general divergence-free action uses the exact entrywise infimum.
There is no finite second derivative assumption in this estimate. -/
theorem DivergenceFreeKernel.interaction_w1 (hd : DivergenceFreeKernel κ) (hk : NegSobolev κ)
    (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e) (h : ParticleSection ρ u e s)
    (hr : TorusW11 r g) (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x)
    (hp : (∫ x, r x ∂torusVolume d) = 1) (hm : GradientSize g M) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      matrixScoreCost d β (M/c) (negativeNorm κ) *
        (particleEntropy (torusVolume d) (ρ s) r + 1/N) := by
  obtain ⟨W,hW⟩ := hd.split hk.attained
  obtain ⟨v,f,G,hv,hf,hs,hb⟩ := hm.bounded_representative hr hc hl hp
  have hi := h.matrix_estimate hs hm.nonneg hb hN hβ he hW (negativeNorm_nonneg _)
  rwa [signedInteraction_congr hv hf,sliceFisher_congr hv hf,
    particleEntropy_congr_reference _ hv] at hi

theorem KernelSplit.first_order_bound (hk : KernelSplit κ W U K) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hb : ∀ j x, |U j x| ≤ B) (hN : 0 < N) (hβ : 0 < β)
    (he : Orthonormal ℝ e) (h : ParticleSection ρ u e s) (hr : TorusW11 r g)
    (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x) (hp : (∫ x, r x ∂torusVolume d) = 1)
    (hm : GradientSize g M) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 2 * sliceFisher ρ u e r g s +
      (matrixScoreCost d β (M/c) K + vectorScoreCost d β B) *
        (particleEntropy (torusVolume d) (ρ s) r + 1/N) := by
  haveI := h.probability
  obtain ⟨v,f,G,hv,hf,hs,hg⟩ := hm.bounded_representative hr hc hl hp
  have h₁ := h.matrix_estimate hs hm.nonneg hg hN hβ he (hk.matrix_split hK) hK
  have h₂ := h.vector_estimate hs hN hβ he (hk.vector_split hK) hB hb
  rw [← signedInteraction_congr hv hf,← sliceFisher_congr hv hf,
    ← particleEntropy_congr_reference _ hv,hk.signed_split hK h.scored hs]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

/-- The bounded velocity is charged only to the divergence. -/
noncomputable def firstOrderCost (κ : KernelDistribution d) (β L : ℝ) : ℝ :=
  matrixScoreCost d β L (negativeNorm κ + 2 * negativeNorm (kernelDiv κ)) +
    vectorScoreCost d β (2 * negativeNorm (kernelDiv κ))

theorem firstOrderCost_nonneg (κ : KernelDistribution d) (hβ : 0 < β) (L : ℝ) :
    0 ≤ firstOrderCost κ β L := by
  have hk := negativeNorm_nonneg κ
  have hd := negativeNorm_nonneg (kernelDiv κ)
  unfold firstOrderCost matrixScoreCost vectorScoreCost
  positivity

theorem interaction_w1 (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e) (h : ParticleSection ρ u e s)
    (hr : TorusW11 r g) (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x)
    (hp : (∫ x, r x ∂torusVolume d) = 1) (hm : GradientSize g M) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 2 * sliceFisher ρ u e r g s + firstOrderCost κ β (M/c) *
        (particleEntropy (torusVolume d) (ρ s) r + 1/N) := by
  obtain ⟨W,U,hW,hU⟩ := kernel_split_divergence hk hd
  have hD := mul_nonneg zero_le_two (negativeNorm_nonneg (kernelDiv κ))
  exact hW.first_order_bound (add_nonneg (negativeNorm_nonneg _) hD)
    hD hU hN hβ he h hr hc hl hp hm
end JabinWang
