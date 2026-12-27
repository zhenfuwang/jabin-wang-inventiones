import JabinWang.JointVector
import JabinWang.Theorem1MarginalFisher

/-!
# Total Fisher cost and the full gradient
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {t s c M B I L : ℝ}

/-- Summing the Fisher integrands before integration recovers the
Euclidean cost of the full gradient, including on the vacuum set. -/
theorem GradientSlab.joint_cost (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hs : ScoreSlab r t c M) (hN : 0 < N) :
    let μ := configurationMeasure (torusVolume d) N t
    let g := fun z => fisherCost (Function.uncurry ρ z) (jointVector w z)
      (jointVector (canonicalScore N e r) z)
    Integrable g μ ∧ (∫ z, g z ∂μ) = N * fisherIntegral ρ w e r t := by
  intro μ g
  have hi (i : Fin N) (_ : i ∈ Finset.univ) : Integrable (coordinateCost ρ w e r i) μ :=
    h.cost_integrable_of_score he hc hs i
  have hg : g = fun z => ∑ i, coordinateCost ρ w e r i z := by
    funext z
    exact jointVector_cost _ _ _ _
  rw [hg]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi, fisherIntegral_coordinates h.probability,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  rfl

theorem jointVector_residual (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) (a : ℝ)
    (hb : ∀ i, ‖canonicalScore N e r i z‖ ≤ L) :
    ‖jointVector w z - jointVector (tensorGradient N e r) z‖ ≤
      ‖jointVector w z - a • jointVector (canonicalScore N e r) z‖ +
        ‖a - tensorFlow N r z.1 z.2‖ * (√N * L) := by
  have ht : jointVector (tensorGradient N e r) z =
      tensorFlow N r z.1 z.2 • jointVector (canonicalScore N e r) z := rfl
  have h := dist_triangle (jointVector w z) (a • jointVector (canonicalScore N e r) z)
    (jointVector (tensorGradient N e r) z)
  simp only [dist_eq_norm, ht, ← sub_smul, norm_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (jointVector_bound _ _ hb) (norm_nonneg _)))

end JabinWang
