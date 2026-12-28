import JabinWang.SignedDecomposition
import JabinWang.InteractionNorms

/-!
# Norm control for the two kernels of Section 2.6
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

theorem frobeniusNegativeNorm_congr {ι : Type*} [Fintype ι] {P Q : CellAction d ι}
    (h : ∀ a φ, PeriodicTest φ → P a φ = Q a φ) :
    frobeniusNegativeNorm P = frobeniusNegativeNorm Q := by
  have he {V} : IsPotential P V ↔ IsPotential Q V := by
    exact ⟨fun hp a φ hφ => (h a φ hφ).symm.trans (hp a φ hφ),
      fun hq a φ hφ => (h a φ hφ).trans (hq a φ hφ)⟩
  refine congrArg sInf (Set.ext fun B => ?_)
  change FrobeniusSize P B ↔ FrobeniusSize Q B
  exact ⟨fun ⟨V,hV⟩ => ⟨V,hV.nonneg,he.mp hV.action,hV.measurable,hV.periodic,hV.bound⟩,
    fun ⟨V,hV⟩ => ⟨V,hV.nonneg,he.mpr hV.action,hV.measurable,hV.periodic,hV.bound⟩⟩

namespace KernelSplit

theorem same_divergence_norm (h : KernelSplit κ W U K) :
    frobeniusNegativeNorm (kernelDiv (functionKernel U)) =
      frobeniusNegativeNorm (kernelDiv κ) :=
  frobeniusNegativeNorm_congr fun _ _ hp => (h.divergence_test_eq hp).symm

theorem remainder_size (h : KernelSplit κ W U K) (hk : 0 ≤ K) :
    PotentialSize (κ - functionKernel U) K := by
  refine ⟨hk,W,fun i φ hφ => ?_,fun i j =>
    ⟨h.matrix_meas i j,h.matrix_per i j,ae_of_all _ (h.matrix_bound i j)⟩⟩
  simpa using (h.matrix_split hk).action i φ hφ

theorem remainder_bound (h : KernelSplit κ W U K) (hk : 0 ≤ K) :
    frobeniusNegativeNorm (κ - functionKernel U) ≤ d * K := by
  have ha := (h.remainder_size hk).frobenius.norm_le
  simpa [Real.sqrt_mul_self] using ha

theorem remainder_density (h : KernelSplit κ W U K) :
    KernelDensity (kernelDiv (κ - functionKernel U)) () (fun _ => 0) :=
  ⟨measurable_const,fun _ _ => rfl,integrable_const 0,fun φ hφ => by
    simp [h.solenoidal φ hφ]⟩

theorem signed_split_sobolev (h : KernelSplit κ W U K) (hk : 0 ≤ K)
    (hs : ParticleSection ρ u e s) (hr : TorusW11 r g) (hc : 0 < c)
    (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x) (hp : (∫ x, r x ∂torusVolume d) = 1)
    (hm : GradientSize g G) :
    signedInteraction (particleSlice ρ s) κ r g =
      signedInteraction (particleSlice ρ s) (κ - functionKernel U) r g +
      signedInteraction (particleSlice ρ s) (functionKernel U) r g := by
  haveI := hs.probability
  obtain ⟨v,a,H,hv,ha,ht⟩ := hm.representative hr hc hl hp
  simpa only [signedInteraction_congr hv ha] using h.signed_split hk hs.scored ht

end KernelSplit
end JabinWang
