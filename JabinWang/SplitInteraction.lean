import JabinWang.SplitNorms

/-!
# The two quarter-dissipation estimates of Section 2.6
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

/-- The coefficient in (41) keeps the norms of the two parts separate.
The divergence norm is computed on the original kernel. -/
noncomputable def splitCost (κ : KernelDistribution d) (U : Fin d → Cell d → ℝ)
    (β c G A B : ℝ) : ℝ :=
  32 * Real.exp 1 ^ 2 *
    (lemma3Cost d β c G A (frobeniusNegativeNorm (κ - functionKernel U)) 0 +
      lemma4Cost d β c G B (frobeniusNegativeNorm (kernelDiv κ)))

theorem splitCost_nonneg (κ : KernelDistribution d) (U : Fin d → Cell d → ℝ)
    (hβ : 0 < β) (hc : 0 < c) (hg : 0 ≤ G) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ splitCost κ U β c G A B := by
  have hx := frobeniusNegativeNorm_nonneg (κ - functionKernel U)
  have hy := frobeniusNegativeNorm_nonneg (kernelDiv κ)
  unfold splitCost lemma3Cost lemma4Cost
  positivity

theorem KernelSplit.interaction_bound (h : KernelSplit κ W U K) (hk : 0 ≤ K)
    (hu : BoundedKernelDensity (functionKernel U) U B)
    (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e) (hs : ParticleSection ρ u e s)
    (hr : SpatialSobolev r D M) (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x)
    (hp : (∫ x, r x ∂torusVolume d) = 1) (hg : GradientSize D.grad G)
    (ha : LpGrowth (torusVolume d) (hessianLength D.hess) A) :
    |signedInteraction (particleSlice ρ s) κ r D.grad| ≤
      β / 2 * sliceFisher ρ u e r D.grad s +
      splitCost κ U β c G A B * (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  have ha₁ := lemma3_sobolev hN hβ he hs hr hc hl hp hg.nonneg hg.entry ha
    ⟨_,h.remainder_size hk⟩ h.remainder_density (B := 0) (by simp)
  have ha₂ := lemma4_sobolev hN hβ he hs hr.w11 hc hl hp hg hu
  rw [h.same_divergence_norm] at ha₂
  rw [h.signed_split_sobolev hk hs hr.w11 hc hl hp hg]
  refine (abs_add_le _ _).trans ((add_le_add ha₁ ha₂).trans_eq ?_)
  unfold splitCost
  ring
end JabinWang
