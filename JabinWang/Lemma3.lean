import JabinWang.Lemma3Bound

/-!
# Lemma 3 with bounded divergence and the negative norm from Definition 1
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
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

theorem KernelDensity.divergence_diagonal (hd : KernelDensity (kernelDiv κ) () f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    ∃ g, DiagonalDensity (kernelDiv κ) (fun _ => g) B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb.exists.choose_spec
  cases isEmpty_or_nonempty (Fin d) with
  | inl he =>
    refine ⟨0,hB,fun _ => ⟨measurable_const,fun _ _ => rfl,integrable_const 0,?_⟩,
      fun _ => by simp [sq_nonneg],fun _ => rfl⟩
    intro φ _
    simp [kernelDiv]
  | inr hn =>
    have hh : BoundedKernelDensity (kernelDiv κ) (fun _ => f) B := by
      refine ⟨hB,fun _ => hd,?_⟩
      filter_upwards [hb] with x hx
      simpa using sq_le_sq.mpr (hx.trans (le_abs_self _))
    obtain ⟨g,hg⟩ := hh.diagonal
    exact ⟨g (),hg⟩

/-- Lemma 3 at one time. The matrix potential is chosen in the proof,
the Hessian moments use the Frobenius norm, and the last constant
only uses the essential bound on the density of the divergence. -/
theorem lemma3 (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (hs : ParticleSection ρ u e s) (h : Slice D r c G)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A)
    (hk : NegSobolev κ) (hd : KernelDensity (kernelDiv κ) () f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B) :
    |signedInteraction (particleSlice ρ s) κ r D.grad| ≤
      β / 4 * sliceFisher ρ u e r D.grad s +
      32 * Real.exp 1 ^ 2 * lemma3Cost d β c G A (frobeniusNegativeNorm κ) B *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  obtain ⟨v,hv⟩ := hd.divergence_diagonal hb
  refine hk.diagonal_bound (C := fun K =>
    β / 4 * sliceFisher ρ u e r D.grad s + 32 * Real.exp 1 ^ 2 * lemma3Cost d β c G A K B *
      (particleEntropy (torusVolume d) (ρ s) r + 1 / N)) ?_ ?_
  · unfold lemma3Cost
    fun_prop
  · intro K W hw
    exact lemma3_of_potential hN hβ he hs h hg hw hv
end JabinWang
