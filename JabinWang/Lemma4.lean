import JabinWang.Lemma4Bound

/-!
# Lemma 4 with the infimum norm from Definition 1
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

theorem BoundedKernelDensity.vector_diagonal (hl : BoundedKernelDensity κ L B) :
    ∃ U, DiagonalDensity κ U B := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl he =>
    exact ⟨L,hl.nonneg,hl.density,fun _ => by simp [sq_nonneg],fun j => isEmptyElim j⟩
  | inr hn => exact hl.diagonal

/-- Lemma 4. The kernel can have a nonzero mean, and its distributional
divergence need not admit a density. The bound uses the infimum over
all bounded potentials of that divergence. No optimizer is required.
The two interaction terms are combined before taking the absolute value. -/
theorem lemma4 (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G) (hm : GradientSize g M)
    (hl : BoundedKernelDensity κ L B) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      32 * Real.exp 1 ^ 2 * lemma4Cost d β c M B (frobeniusNegativeNorm (kernelDiv κ)) *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  obtain ⟨J,hj⟩ := hl.vector_diagonal
  have hd : NegSobolev (kernelDiv κ) := ⟨B,hj.div_size.choose_spec.size⟩
  refine hd.diagonal_bound (C := fun D =>
    β / 4 * sliceFisher ρ u e r g s + 32 * Real.exp 1 ^ 2 * lemma4Cost d β c M B D *
      (particleEntropy (torusVolume d) (ρ s) r + 1 / N)) ?_ ?_
  · unfold lemma4Cost
    fun_prop
  · intro D V hv
    exact lemma4_of_potential hN hβ he h hr hm hj (U := V ()) hv

/-- A bounded function defines the required distribution without any
assumption on the size or regularity of its derivatives. -/
theorem boundedKernelDensity_of_function (hB : 0 ≤ B) (hl : ∀ j, Measurable (L j))
    (hp : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (L j) (fun k => (b k : ℝ)))
    (hb : ∀ᵐ x ∂torusVolume d, ∑ j, L j x ^ 2 ≤ B ^ 2) :
    BoundedKernelDensity (functionKernel L) L B := by
  refine ⟨hB,fun j => ⟨hl j,hp j,?_,fun _ _ => rfl⟩,hb⟩
  refine Integrable.of_bound (hl j).aestronglyMeasurable B ?_
  filter_upwards [hb] with x hx
  exact abs_le_of_sq_le_sq ((single_le_sum (f := fun k => L k x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans hx) hB
end JabinWang
