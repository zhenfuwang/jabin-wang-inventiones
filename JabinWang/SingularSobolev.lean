import JabinWang.SingularConvolution

/-!
# First order reference bounds from the Sobolev assumptions in Theorem 1
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : Cell d → ℝ} {P Q V W : Fin d → Cell d → ℝ}

theorem w1_slice (hp : TorusSobolev p M) :
    W1Slice p (sobolevGradientBound d M) (sobolevGradientBound d M) := by
  obtain ⟨D,hD⟩ := torusSobolev_iff.mp hp
  exact ⟨ae_restrict_of_ae (hD.density.essential_bound hD.grad hD.weak.1),_,
    hD.w11,fun j => ae_restrict_of_ae (hD.gradient j)⟩

theorem first_order (hr : TorusReferenceData r T c) : ∃ G, W1Reference r T c G G := by
  obtain ⟨M,_,hs⟩ := hr.spatial
  have hG := sobolevGradientBound_nonneg d M
  exact ⟨_,hr.measurable,hr.periodic,hr.initial,hr.lower,hs.mono fun t ht => w1_slice ht,hG,hG⟩

theorem of_exponent {S : Set ℝ} (hr : TorusReference r T c S) (hS : referenceExponent d ∈ S) :
    ∃ G, W1Reference r T c G G :=
  first_order (hr.data hS).1

end SingularFlow

end JabinWang
