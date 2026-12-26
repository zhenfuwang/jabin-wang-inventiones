import JabinWang.PairAction

/-!
# Particle actions of bounded function kernels

For a component represented by a bounded measurable periodic function,
intrinsic regularization gives the usual mollification. The limit recovers
the off-diagonal particle sum without prescribing the value at the origin.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology

variable {d N : ℕ} {ι : Type*} {κ : CellAction d ι} {a : ι}
  {k : Cell d → ℝ} {K : ℝ} {μ : Measure (ℝ × (Fin N → Cell d))}
  {b : ℝ × (Fin N → Cell d) → ℝ}

/-- At every integrable particle weight the regularized sums converge to
the ordinary pair sum. -/
theorem tendsto_particleAction_of_function
    (hκ : ∀ φ, PeriodicTest φ → κ a φ = ∫ x, k x * φ x ∂torusVolume d)
    (hm : Measurable k)
    (hp : ∀ u : Fin d → ℤ, Function.Periodic k (fun j => (u j : ℝ)))
    (hB : ∀ x, |k x| ≤ K) (hac : RelativeAC μ) (i : Fin N) (hb : Integrable b μ) :
    Tendsto (fun n => pairRow μ i b (regularizedAction κ a n)) atTop
      (𝓝 (pairRow μ i b k)) := by
  simp only [regularizedAction_of_function hκ hm hp hB]
  exact pairRow_tendsto_offDiagonal hac i hb hm hB

/-- The distributional particle action agrees with the classical
off-diagonal interaction for a bounded function kernel. -/
theorem particleAction_of_function
    (hκ : ∀ φ, PeriodicTest φ → κ a φ = ∫ x, k x * φ x ∂torusVolume d)
    (hm : Measurable k)
    (hp : ∀ u : Fin d → ℤ, Function.Periodic k (fun j => (u j : ℝ)))
    (hB : ∀ x, |k x| ≤ K) (hac : RelativeAC μ) (i : Fin N) (hb : Integrable b μ) :
    particleAction μ κ a i b = pairRow μ i b k :=
  (tendsto_particleAction_of_function hκ hm hp hB hac i hb).limUnder_eq

end JabinWang
