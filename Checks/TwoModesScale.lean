import Checks.TwoModesBounds
import JabinWang.GradientLowerScale

/-!
# Recovering the observation scale from convergence
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem truncated_bounds (hT : 0 < T) (ha : 0 < a) (hb : a ≤ 1)
    (hw : CompactEntropySolution (particles a T N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 T) (hk : 0 < k) (hle : k ≤ N) :
    let cost := fun j : ℕ => ENNReal.ofReal (T * factor T * min (√((k:ℝ)^j * a^2)) 1)
    cost 1 ≤ marginalDerivativeError k w shearBasis reference T ∧
    cost 2 ≤ euclideanSobolevError k (particles a T N) w shearBasis reference T ∧
    cost 3 ≤ marginalSobolevError k (particles a T N) w shearBasis reference T := by
  exact gradient_lower_scale (mul_pos hT (factor_pos T)).le ha.le hk
    (gradient_bounds hT ha hb hw hk hle)

alias tendsto_of_truncated := JabinWang.tendsto_of_truncated_sqrt

end JabinWang.Checks.TwoModes
