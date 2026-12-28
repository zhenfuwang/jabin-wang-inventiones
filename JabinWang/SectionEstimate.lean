import JabinWang.SectionFisher
import JabinWang.InteractionSplit

/-!
# A common concentration step for the two signed interaction estimates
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
namespace ParticleSection

variable {m : ℕ} {φ : Cell d → Cell d → ℝ}
  {V : Fin m → Cell d → Cell d → ℝ} {A : Fin m → Cell d → E}
  {a : Fin N → Fin m → ℝ × (Fin N → Cell d) → ℝ}

theorem pair_expansion (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G)
    (he : ∀ x, meanInteraction φ x = ∑ i, ∑ k, a i k (s,x))
    (hi : ∀ i k, Integrable (a i k) (particleSlice ρ s)) :
    pairAverage (law r) (density ρ s r) φ =
      (∑ i, ∑ k, ∫ z, a i k z ∂particleSlice ρ s) / N := by
  unfold pairAverage
  simp_rw [he]
  rw [(h.change hr (fun z => ∑ i, ∑ k, a i k z)).1,
    integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun k _ => hi i k))]
  simp_rw [fun i => integral_finset_sum univ (fun k _ => hi i k)]

theorem score_expansion (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G)
    (hv : ∀ k, Measurable (Function.uncurry (V k))) (hb : ∀ k x y, |V k x y| ≤ K)
    (he : ∀ i k z, ⟪sliceResidual u e r g i z, A k (z.2 i)⟫ = a i k z)
    (hi : ∀ i k, Integrable (a i k) (particleSlice ρ s)) :
    scoreFluctuation (law r) (density ρ s r)
        (fun i x => sliceResidual u e r g i (s,x)) A V =
      (∑ i, ∑ k, ∫ z, a i k z * fluct r (V k) i z ∂particleSlice ρ s) / N := by
  haveI := hr.probability
  unfold scoreFluctuation
  simp_rw [he]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  refine (h.change hr (fun z => ∑ k, a i k z * fluct r (V k) i z)).1.trans ?_
  exact integral_finset_sum univ (fun k _ => (weighted_centered_row (law r) (hi i k)
    (hv k) (hb k) i).1)

/-- For either decomposition the score term costs one quarter of the
relative Fisher information. Both signs of the remaining pair term are
controlled by the same estimate. -/
theorem estimate (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G)
    (hN : 0 < N) (hβ : 0 < β) (P : InteractionSplit (law r))
    (Z : Fin P.m → Cell d → E) {C I : ℝ} (hC : 0 ≤ C) (ha : P.a = C / β)
    (hZ : ∀ x v, ∑ k, ⟪v, Z k x⟫ ^ 2 ≤ C * ‖v‖ ^ 2)
    (hi : I ≤ |scoreFluctuation (law r) (density ρ s r)
        (fun i x => sliceResidual u e r g i (s,x)) Z P.V| +
        |pairAverage (law r) (density ρ s r) P.φ|) :
    I ≤ β / 4 * sliceFisher ρ u e r g s +
      P.coefficient * (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  haveI := hr.probability
  obtain ⟨hf, hH⟩ := h.tilted hr hN
  obtain ⟨hu, hF⟩ := h.tilted_fisher hr
  have hq := abs_scoreFluctuation_le (u := fun i x => sliceResidual u e r g i (s,x))
    (W := Z) hf hu hβ hC hZ P.V_meas P.B_nonneg P.V_bound
  rw [hF, ← ha] at hq
  have hp := P.remainder_le hf hN
  rw [hH] at hp
  refine hi.trans ((add_le_add hq le_rfl).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl hp

end ParticleSection
end JabinWang
