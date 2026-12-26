import JabinWang.EmpiricalTransfer

/-!
# Particle-slice formulas for normalized averages

Changing density from the product reference law to the particle law
identifies the normalized quantities used in Theorems 3 and 4 with
the integrals in the translation identity.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d m : ℕ} {D : InteractionFields (Cell d) d} {r : Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {s c G K : ℝ}

/-- The relative density at a fixed time. -/
noncomputable def density (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (r : Cell d → ℝ)
    (x : Fin N → Cell d) : ℝ :=
  ρ s x / productDensity N r x

/-- The empirical row after subtracting the reference convolution. -/
noncomputable def fluct (r : Cell d → ℝ) (V : Cell d → Cell d → ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  empiricalRowMean (rowFluctuation (law r) V) i z.2

/-- Expansion of the original curvature kernel. -/
theorem curvature_average (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (x : Fin N → Cell d) :
    meanInteraction (tensorKernel (law r) D.V (ratio D r) (fun _ _ => 0)) x =
      ∑ i, ∑ k, ratio D r k (x i) * empiricalRowMean (rowFluctuation (law r) (D.V k)) i x := by
  simp only [meanInteraction, pairSum, tensorKernel, empiricalRowMean,
    rowFluctuation, integral_zero, sub_zero]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, ← mul_div_assoc, mul_comm]

/-- The column mean is repeated exactly N times under the pair sum. -/
theorem centered_average (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (x : Fin N → Cell d) :
    meanInteraction (centered D r) x =
      ∑ i, ∑ k, (score D r (col k) (x i) *
        empiricalRowMean (rowFluctuation (law r) (reversed D r k)) i x -
        columnMean D r k (x i)) := by
  simp only [meanInteraction, pairSum, centered, sum_sub_distrib, sub_div]
  congr 1
  · rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, empiricalRowMean, mul_div_assoc]
  · rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_pos.mpr i.pos).ne']

namespace Slice

theorem change_slice (h : Slice D r c G) (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    (g : ℝ × (Fin N → Cell d) → ℝ) :
    (∫ x, density ρ s r x * g (s, x) ∂Measure.pi fun _ => law r) = ∫ z, g z ∂particleSlice ρ s := by
  have hprod := withDensity_productDensity N (fun z => (h.pos z).le) h.continuous.measurable h.mass
  have hpos (x : Fin N → Cell d) : 0 < productDensity N r x := prod_pos fun _ _ => h.pos _
  rw [integral_particleSlice hm hp]
  unfold law density
  rw [← hprod]
  exact (ratio_change (ae_of_all _ fun x => (hpos x).le) (integral_productDensity N h.mass)
    (ae_of_all _ fun x hx => ((hpos x).ne' hx).elim) (fun x => g (s, x))).1

theorem pair_expansion (h : Slice D r c G) (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    {φ : Cell d → Cell d → ℝ}
    {g : Fin N → Fin m → ℝ × (Fin N → Cell d) → ℝ}
    (he : ∀ x, meanInteraction φ x = ∑ i, ∑ k, g i k (s, x))
    (hi : ∀ i k, Integrable (g i k) (particleSlice ρ s)) :
    pairAverage (law r) (density ρ s r) φ =
      (∑ i, ∑ k, ∫ z, g i k z ∂particleSlice ρ s) / N := by
  unfold pairAverage
  simp_rw [he]
  rw [h.change_slice hm hp (fun z => ∑ i, ∑ k, g i k z),
    integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun k _ => hi i k))]
  simp_rw [fun i => integral_finset_sum univ (fun k _ => hi i k)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem score_expansion (h : Slice D r c G) (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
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
  refine (h.change_slice hm hp (fun z => ∑ k, g i k z * fluct r (V k) i z)).trans ?_
  exact integral_finset_sum univ (fun k _ => (weighted_centered_row (law r) (hi i k)
    (hv k) (hb k) i).1)

end Slice
end JabinWang.FirstOrder
