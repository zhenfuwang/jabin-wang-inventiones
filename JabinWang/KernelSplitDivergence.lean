import JabinWang.DivergenceRepresentative
import JabinWang.KernelAddition

/-!
# Separate bounds on the two potentials in the kernel decomposition
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {κ : KernelDistribution d}

theorem PotentialSize.neg {ι : Type*} {u : CellAction d ι} {B : ℝ}
    (h : PotentialSize u B) : PotentialSize (-u) B := by
  obtain ⟨hb,V,hv,hm⟩ := h
  refine ⟨hb,-V,?_,fun i j => ⟨(hm i j).1.neg,fun b x =>
    congrArg Neg.neg ((hm i j).2.1 b x),?_⟩⟩
  · intro i φ hφ
    simp only [Pi.neg_apply,hv i φ hφ,neg_mul,integral_neg,Finset.sum_neg_distrib]
  simpa only [Pi.neg_apply,abs_neg] using (hm i j).2.2

theorem PotentialSize.sub {ι : Type*} {u v : CellAction d ι} {A B : ℝ}
    (h : PotentialSize u A) (h' : PotentialSize v B) : PotentialSize (u - v) (A+B) :=
  sub_eq_add_neg u v ▸ h.add h'.neg

theorem kernelDiv_sub (κ τ : KernelDistribution d) :
    kernelDiv (κ - τ) = kernelDiv κ - kernelDiv τ := by
  funext i φ
  simp only [kernelDiv, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

/-- Choose a single pair of potentials with separate bounds. The vector
part in the entropy production depends only on the divergence. -/
theorem kernel_split_divergence (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∃ W U, KernelSplit κ W U (negativeNorm κ + 2 * negativeNorm (kernelDiv κ)) ∧
      ∀ j x, |U j x| ≤ 2 * negativeNorm (kernelDiv κ) := by
  let B := 2 * negativeNorm (kernelDiv κ)
  have hB : 0 ≤ B := mul_nonneg zero_le_two (negativeNorm_nonneg _)
  obtain ⟨U,hU,he⟩ := DivergenceEstimate.representative hd
  have hu : PotentialSize (functionKernel U) B := by
    choose V hV hper hbound htest using fun i =>
      exists_periodic_primitive hB (hU.vector_meas i) (hU.vector_per i) (hU.vector_bound i)
        (hU.mean_zero i)
    exact ⟨hB,V,htest,fun i j => ⟨hV i j,hper i j,ae_of_all _ (hbound i j)⟩⟩
  have hz : DivergenceFreeKernel (κ - functionKernel U) := by
    intro φ hφ
    rw [kernelDiv_sub,Pi.sub_apply,Pi.sub_apply,he φ hφ,sub_self]
  obtain ⟨W,hW⟩ := hz.split (hk.attained.sub hu)
  refine ⟨W,U,⟨hW.matrix_meas,hW.matrix_per,hW.matrix_bound,hW.matrix_zero,
    hU.vector_meas,hU.vector_per,fun j x =>
      (hU.vector_bound j x).trans (le_add_of_nonneg_left (negativeNorm_nonneg _)),
    hU.vector_zero,hU.mean_zero,?_,fun φ hφ => (he φ hφ).trans (hU.divergence φ hφ)⟩,
    hU.vector_bound⟩
  intro i φ hφ
  have h := hW.action i φ hφ
  simp only [Pi.sub_apply,Pi.zero_apply,zero_mul,integral_zero,functionKernel] at h
  linarith only [h]

end JabinWang
