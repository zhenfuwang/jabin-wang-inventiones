import JabinWang.KernelAssembly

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
  have hu := hU.centered_size hB
  obtain ⟨W,hW⟩ := hU.assemble he (hk.attained.sub hu)
    (le_add_of_nonneg_left (negativeNorm_nonneg _))
  exact ⟨W,U,hW,hU.vector_bound⟩

end JabinWang
