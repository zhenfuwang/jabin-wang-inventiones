import JabinWang.FrobeniusTriangle
import JabinWang.EuclideanDivergence
import JabinWang.KernelAssembly
import JabinWang.SplitCoefficients

/-!
# The Section 2.6 decomposition in the Euclidean and Frobenius norms
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} [Fintype ι] {P : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {A B : ℝ} {κ : KernelDistribution d}

/-- The size of the force and of its divergence in the same convention
as the infimum in Lemmas 3 and 4. -/
noncomputable def frobeniusKernelNorm (κ : KernelDistribution d) : ℝ :=
  frobeniusNegativeNorm κ + frobeniusNegativeNorm (kernelDiv κ)

theorem frobeniusKernelNorm_nonneg (κ : KernelDistribution d) :
    0 ≤ frobeniusKernelNorm κ :=
  add_nonneg (frobeniusNegativeNorm_nonneg _) (frobeniusNegativeNorm_nonneg _)

theorem kernelNorm_le_frobeniusKernelNorm (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    kernelNorm κ ≤ frobeniusKernelNorm κ :=
  add_le_add hk.frobenius_bounds.1 hd.frobenius_bounds.1

/-- The vector component has the stated factor two, independent of
dimension. The factor d only charges the periodic primitives of U. -/
structure FrobeniusSplit (κ : KernelDistribution d) (W : Fin d → Fin d → Cell d → ℝ)
    (U : Fin d → Cell d → ℝ) (B : ℝ) : Prop extends KernelSplit κ W U B where
  nonneg : 0 ≤ B
  velocity : vectorSup U ≤ 2 * frobeniusNegativeNorm (kernelDiv κ)
  remainder : frobeniusNegativeNorm (κ - functionKernel U) ≤
    frobeniusNegativeNorm κ + 2 * d * frobeniusNegativeNorm (kernelDiv κ)

theorem frobenius_split (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∃ W U B, FrobeniusSplit κ W U B := by
  let D := frobeniusNegativeNorm (kernelDiv κ)
  have hD : 0 ≤ 2 * D := mul_nonneg zero_le_two (frobeniusNegativeNorm_nonneg _)
  obtain ⟨V,hV⟩ := hd.frobenius_attained
  obtain ⟨U,hu,he,hb⟩ := hV.centered_divergence
  have hp := hu.centered_size hD
  have hs := hk.attained.sub hp
  obtain ⟨W,hW⟩ := hu.assemble he hs (le_add_of_nonneg_left (negativeNorm_nonneg _))
  refine ⟨W,U,_,hW,hs.1,vectorSup_le hb,?_⟩
  refine (frobeniusNegativeNorm_sub_le hk ⟨_,hp⟩).trans (add_le_add le_rfl ?_)
  have ht : frobeniusNegativeNorm (functionKernel U) ≤ d * (2 * D) := by
    simpa [Real.sqrt_mul_self] using hp.frobenius.norm_le
  exact ht.trans_eq (by unfold D; ring)

namespace FrobeniusSplit
variable {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}

theorem velocity_le (h : FrobeniusSplit κ W U B) :
    vectorSup U ≤ 2 * frobeniusKernelNorm κ :=
  h.velocity.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (frobeniusNegativeNorm_nonneg _)) zero_le_two)

theorem remainder_le (h : FrobeniusSplit κ W U B) :
    frobeniusNegativeNorm (κ - functionKernel U) ≤ (1 + 2 * d) * frobeniusKernelNorm κ := by
  refine h.remainder.trans ?_
  unfold frobeniusKernelNorm
  have h1 := frobeniusNegativeNorm_nonneg κ
  have h2 := frobeniusNegativeNorm_nonneg (kernelDiv κ)
  linarith only [h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h1]

end FrobeniusSplit
end JabinWang
