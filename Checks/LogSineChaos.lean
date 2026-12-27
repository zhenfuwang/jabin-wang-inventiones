import JabinWang.LogSineGradient
import JabinWang.ProductChaos
import Checks.GibbsTheorem

/-!
# Propagation of chaos for a potential with no Lipschitz representative
-/

namespace JabinWang
namespace Checks

open MeasureTheory Filter
open scoped Topology

/-- A fixed positive viscosity, no external field and a uniform product
initial law. The kernel satisfies both assumptions of Theorem 1 even
though its horizontal component is essentially unbounded. -/
theorem logarithmic_gradient_chaos {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis (Fin 2) ℝ E) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let κ := gradientDistribution LogSine.potential
    let C := Real.exp (FirstOrder.quadraticGrowth κ σ 1 (FirstOrder.size r T) * T) - 1
    ∃ v ρ, InitialFamily (fun N => productDensity N (r 0)) ρ r v e 0 0 κ T σ 1 (fun _ => σ) ∧
      (∀ N, 0 < N → intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
        ∀ m, 0 < m → intervalMarginalError m (ρ N) v T ≤
          ENNReal.ofReal (Real.sqrt (2 * m * C) / Real.sqrt N)) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0) := by
  have hk := LogSine.potential_mem
  have hd := LogSine.divergence_mem
  have hr := uniform_reference 2 T
  have hF := zero_field e
  have hf := uniform_torusFlux hk hF σ T
  have heq := (hf.interior.spaceTime hT le_rfl hr (referenceExponent_mem 2) hk hd
    e.orthonormal hF).compact
  exact corollary1_product_equal hT hσ one_pos e hk hd hF MemLp.zero hr heq

end Checks

end JabinWang
