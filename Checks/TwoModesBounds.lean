import Checks.TwoModesSlab
import JabinWang.EuclideanGradientLower

/-!
# Simultaneous lower bounds for three marginal gradient errors
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem gradient_bounds (hT : 0 < T) (ha : 0 < a) (hb : a ≤ 1)
    (hw : CompactEntropySolution (particles a T N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 T) (hk : 0 < k) (hle : k ≤ N) :
    let L := T * factor T * min (√k * a) 1
    ENNReal.ofReal L ≤ marginalDerivativeError k w shearBasis reference T ∧
    ENNReal.ofReal (√k * L) ≤ euclideanSobolevError k (particles a T N) w shearBasis reference T ∧
    ENNReal.ofReal (k * L) ≤ marginalSobolevError k (particles a T N) w shearBasis reference T := by
  have hN := hk.trans_le hle
  obtain ⟨B,hr⟩ := regularity hT.le
  have h := theorem1_w1_marginal_fisher hN hT zero_lt_one (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 hr (flux hT) hw
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (initial hT.le hN ha.le hb))
  let b := Fin.castLEEmb hle
  exact h.lower_bounds hk b (slab_lower hT ha hb b h.joint (h.reference k))

end JabinWang.Checks.TwoModes
