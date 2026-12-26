import JabinWang.Theorem1NegativeSobolev

/-!
# Boundary cases for the distributional kernel

Test the infimum at zero and the diagonal at one particle. Check that
changing the decomposition preserves both terms of the reference PDE.
-/

namespace JabinWang.Checks
open MeasureTheory

variable {d : ℕ}

theorem zero_size (ι : Type*) :
    PotentialSize (0 : CellAction d ι) 0 := by
  refine ⟨le_rfl, 0, ?_, fun _ _ => ⟨measurable_const, fun _ _ => rfl, ?_⟩⟩
  · intro i φ _
    simp
  · simp

/-- Neither potential can retain a nonzero representative when the
negative norm vanishes. No division by a positive norm is needed. -/
theorem zero_kernel_split : kernelNorm (0 : KernelDistribution d) = 0 ∧
    KernelSplit (0 : KernelDistribution d) 0 0 0 := by
  have hd : kernelDiv (0 : KernelDistribution d) = 0 := by
    funext i φ
    simp [kernelDiv]
  have hz (ι : Type) : negativeNorm (0 : CellAction d ι) = 0 :=
    le_antisymm (zero_size ι).norm_le (negativeNorm_nonneg _)
  have hk : kernelNorm (0 : KernelDistribution d) = 0 := by
    rw [kernelNorm, hd, hz, hz, zero_add]
  have hdiv : NegSobolev (kernelDiv (0 : KernelDistribution d)) := hd.symm ▸
    (show NegSobolev (0 : CellAction d Unit) from ⟨0, zero_size Unit⟩)
  obtain ⟨W, U, h⟩ := kernel_decomposition ⟨0, zero_size (Fin d)⟩ hdiv
  rw [hk, mul_zero] at h
  have hW : W = 0 := by
    funext i j x
    exact abs_nonpos_iff.mp (h.matrix_bound i j x)
  have hU : U = 0 := by
    funext i x
    exact abs_nonpos_iff.mp (h.vector_bound i x)
  rw [hW, hU] at h
  exact ⟨hk, h⟩

variable {κ : KernelDistribution d} {W W' : Fin d → Fin d → Cell d → ℝ}
  {U U' : Fin d → Cell d → ℝ} {K K' : ℝ}

example (h : KernelSplit κ W U K) (x : Fin 1 → Cell d) (k : Fin (d * d)) (i : Fin d) :
    empiricalRowMean (translatedMatrix W k) 0 x = 0 ∧
    empiricalRowMean (fun y z => U i (y - z)) 0 x = 0 := by
  simp [empiricalRowMean, translatedMatrix, h.matrix_zero, h.vector_zero]

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Fin d → E)
    {q M : ℝ} {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
    (hr : SpatialSobolev (r q) (P q) M)
    (h : KernelSplit κ W U K) (h' : KernelSplit κ W' U' K') (x : Cell d) :
    meanVelocity W U r P e q x = meanVelocity W' U' r P e q x ∧
    meanDivergence U P q x = meanDivergence U' P q x := by
  obtain ⟨hv, hd⟩ := h.convolution_eq hr e x
  obtain ⟨hv', hd'⟩ := h'.convolution_eq hr e x
  exact ⟨hv.symm.trans hv', hd.symm.trans hd'⟩

end JabinWang.Checks
