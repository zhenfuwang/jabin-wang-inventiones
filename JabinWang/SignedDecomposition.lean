import JabinWang.SignedTransfer
import JabinWang.KernelSplitDivergence

/-!
# The signed interaction splits before the entropy estimate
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

namespace KernelSplit

theorem divergence_test_eq (h : KernelSplit κ W U K) {φ : Cell d → ℝ} (hp : PeriodicTest φ) :
    kernelDiv κ () φ = kernelDiv (functionKernel U) () φ :=
  h.divergence φ hp

theorem solenoidal (h : KernelSplit κ W U K) :
    DivergenceFreeKernel (κ - functionKernel U) := by
  intro φ hφ
  rw [kernelDiv_sub,Pi.sub_apply,Pi.sub_apply,h.divergence_test_eq hφ,sub_self]

theorem matrix_split (h : KernelSplit κ W U K) (hk : 0 ≤ K) :
    KernelSplit (κ - functionKernel U) W 0 K := by
  refine ⟨h.matrix_meas,h.matrix_per,h.matrix_bound,h.matrix_zero,
    fun _ => measurable_const,fun _ _ _ => rfl,fun _ _ => by simpa using hk,
    fun _ => rfl,fun _ => by simp,?_,?_⟩
  · intro i φ hφ
    simp only [Pi.sub_apply,h.action i _ hφ,functionKernel,Pi.zero_apply,zero_mul,integral_zero]
    ring
  · intro φ hφ
    simp [h.solenoidal φ hφ]

theorem vector_split (h : KernelSplit κ W U K) (hk : 0 ≤ K) :
    KernelSplit (functionKernel U) 0 U K := by
  refine ⟨fun _ _ => measurable_const,fun _ _ _ _ => rfl,
    fun _ _ _ => by simpa using hk,fun _ _ => rfl,h.vector_meas,h.vector_per,
    h.vector_bound,h.vector_zero,h.mean_zero,?_,fun _ _ => rfl⟩
  intro i φ _
  simp [functionKernel]

/-- Work at the level of the actual distributional actions. A
bounded mean-zero field carries the entire divergence. The singular
remainder is divergence-free. -/
theorem signed_split (h : KernelSplit κ W U K) (hk : 0 ≤ K)
    (hs : ScoredLaw μ u e) (hr : RelativeFlow.State r g c G) :
    signedInteraction μ κ r g =
      signedInteraction μ (κ - functionKernel U) r g +
      signedInteraction μ (functionKernel U) r g := by
  rw [hs.transfer h hr,hs.transfer (h.matrix_split hk) hr,hs.transfer (h.vector_split hk) hr]
  simp [reverseEntry,columnEntry,fluct,empiricalRowMean,rowFluctuation]

end KernelSplit
end JabinWang
