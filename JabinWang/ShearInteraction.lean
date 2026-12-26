import JabinWang.CoordinatePrimitive
import JabinWang.FunctionEstimate
import JabinWang.DivergenceFreeKernel

/-!
# A family of unbounded divergence-free function kernels

A centered integrable profile in coordinate j gives an interaction
parallel to coordinate i. For distinct i and j the divergence is zero.
Both the kernel and its centered absolute components have bounded
divergence potentials.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {u : ℝ → ℝ} {i j : Fin d}

/-- A single tangential component with its spatial mean removed. -/
noncomputable def shearInteraction (i j : Fin d) (u : ℝ → ℝ) (a : Fin d) : Cell d → ℝ :=
  fun x => if a = i then circleCentered u (x j) else 0

theorem shearInteraction_solenoidal (hi : Integrable u (volume.restrict (Ico 0 1)))
    (hij : i ≠ j) : DivergenceFreeKernel (functionKernel (shearInteraction i j u)) := by
  intro φ hφ
  rw [kernelDiv, Finset.sum_eq_single i]
  · simpa [functionKernel, shearInteraction] using
      coordinate_transverse (circleCentered_integrable hi) hij.symm hφ
  · intro a _ ha
    simp [functionKernel, shearInteraction, ha]
  · simp

theorem shearInteraction_mem (hi : Integrable u (volume.restrict (Ico 0 1))) (i j : Fin d) :
    NegSobolev (functionKernel (shearInteraction i j u)) := by
  obtain ⟨hm, B, hb⟩ := circlePrimitive_bounded hi
  have hB := (norm_nonneg _).trans (hb 0)
  let V := fun (a b : Fin d) (x : Cell d) =>
    if a = i ∧ b = j then circlePrimitive u (x j) else 0
  refine ⟨B, hB, V, ?_, ?_⟩
  · intro a φ hφ
    by_cases ha : a = i
    · rw [Finset.sum_eq_single j]
      · simpa [functionKernel, shearInteraction, V, ha] using coordinate_parts hi j hφ
      · intro b _ hbj
        simp [V, hbj]
      · simp
    · simp [functionKernel, shearInteraction, V, ha]
  · intro a b
    by_cases h : a = i ∧ b = j
    · simp only [V, if_pos h]
      exact ⟨hm.comp (measurable_pi_apply j),
        fun z x => circlePrimitive_periodic u (z j) (x j), ae_of_all _ fun _ => hb _⟩
    · simp only [V, if_neg h]
      exact ⟨measurable_const, fun _ _ => rfl, ae_of_all _ fun _ => abs_zero.trans_le hB⟩

theorem shearInteraction_kernel (hm : Measurable u)
    (hp : ∀ b : ℤ, Function.Periodic u (b : ℝ))
    (hi : Integrable u (volume.restrict (Ico 0 1))) (hij : i ≠ j) :
    IntegrableKernel (shearInteraction i j u) 0 := by
  refine ⟨?_, ?_, ?_, measurable_const, fun _ _ => rfl, integrable_const _, ?_⟩
  · intro a
    unfold shearInteraction
    by_cases ha : a = i
    · simp only [if_pos ha, circleCentered]
      exact (hm.comp (measurable_pi_apply j)).sub_const _
    · simp only [if_neg ha]
      exact measurable_const
  · intro a b x
    simp only [shearInteraction, circleCentered, Pi.add_apply, hp (b j) (x j)]
  · intro a
    unfold shearInteraction
    by_cases ha : a = i
    · simp only [if_pos ha]
      exact integrable_coordinate (circleCentered_integrable hi) j
    · simp only [if_neg ha]
      exact integrable_const _
  · intro φ hφ
    simp [shearInteraction_solenoidal hi hij φ hφ]

theorem absolutePotential_zero (d : ℕ) : AbsolutePotential (0 : Cell d → ℝ) := by
  exact ⟨0, 0, fun _ => MemLp.zero, fun _ _ => by simp⟩

theorem shearInteraction_absolute (hi : Integrable u (volume.restrict (Ico 0 1))) (i j a : Fin d) :
    AbsolutePotential (shearInteraction i j u a) := by
  unfold shearInteraction
  by_cases ha : a = i
  · simpa only [if_pos ha] using
      coordinate_absolutePotential (circleCentered_integrable hi) j
  · simp only [if_neg ha]
    exact absolutePotential_zero d

end JabinWang
