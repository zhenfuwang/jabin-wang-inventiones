import JabinWang.EmpiricalTransfer

/-!
# Normalized averages under a change of reference law
-/

namespace JabinWang
namespace FirstOrder

open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {D : InteractionFields (Cell d) d} {r : Cell d → ℝ} {M K c G s : ℝ}

variable {m : ℕ}

/-- The relative density at a fixed time. -/
noncomputable def density (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (r : Cell d → ℝ)
    (x : Fin N → Cell d) : ℝ :=
  ρ s x / productDensity N r x

/-- The empirical row after subtracting the reference convolution. -/
noncomputable def fluct (r : Cell d → ℝ) (V : Cell d → Cell d → ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  empiricalRowMean (rowFluctuation (law r) V) i z.2

/-- The integral identity needed to expand signed interactions. This
condition is independent of higher derivatives of the reference. -/
structure SliceChange (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (r : Cell d → ℝ) : Prop where
  probability : IsProbabilityMeasure (law r)
  formula : ∀ g : ℝ × (Fin N → Cell d) → ℝ,
    (∫ x, density ρ s r x * g (s,x) ∂Measure.pi fun _ => law r) =
      ∫ z, g z ∂particleSlice ρ s

namespace SliceChange

theorem pair_expansion (h : SliceChange ρ s r)
    {φ : Cell d → Cell d → ℝ}
    {g : Fin N → Fin m → ℝ × (Fin N → Cell d) → ℝ}
    (he : ∀ x, meanInteraction φ x = ∑ i, ∑ k, g i k (s, x))
    (hi : ∀ i k, Integrable (g i k) (particleSlice ρ s)) :
    pairAverage (law r) (density ρ s r) φ =
      (∑ i, ∑ k, ∫ z, g i k z ∂particleSlice ρ s) / N := by
  unfold pairAverage
  simp_rw [he]
  rw [h.formula (fun z => ∑ i, ∑ k, g i k z),
    integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun k _ => hi i k))]
  simp_rw [fun i => integral_finset_sum univ (fun k _ => hi i k)]

theorem score_expansion (h : SliceChange ρ s r)
    {V : Fin m → Cell d → Cell d → ℝ} {W : Fin m → Cell d → E}
    {u : Fin N → (Fin N → Cell d) → E}
    {g : Fin N → Fin m → ℝ × (Fin N → Cell d) → ℝ}
    (hv : ∀ k, Measurable (Function.uncurry (V k))) (hb : ∀ k x y, |V k x y| ≤ K)
    (he : ∀ i k x, ⟪u i x, W k (x i)⟫ = g i k (s, x))
    (hi : ∀ i k, Integrable (g i k) (particleSlice ρ s)) :
    scoreFluctuation (law r) (density ρ s r) u W V =
      (∑ i, ∑ k, ∫ z, g i k z * fluct r (V k) i z ∂particleSlice ρ s) / N := by
  haveI := h.probability
  unfold scoreFluctuation
  simp_rw [he]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  refine (h.formula (fun z => ∑ k, g i k z * fluct r (V k) i z)).trans ?_
  exact integral_finset_sum univ (fun k _ => (weighted_centered_row (law r) (hi i k)
    (hv k) (hb k) i).1)

end SliceChange
end FirstOrder
end JabinWang
