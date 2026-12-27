import Checks.SignPartition
import JabinWang.OptimalSquares

/-!
# Exact best constants on the torus for the two exponential square bounds
-/

namespace JabinWang
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology


namespace Checks.Parity

/-- At the tilt used in Proposition 3 the universal upper constant
cannot be made smaller than √2, even for this fixed sampling law. -/
theorem optimal_proposition3 (C : ℝ) :
    EmpiricalSquareBound (torusVolume 2) (1 / 4) C ↔ √2 ≤ C := by
  rw [fair.empirical_bound_iff (by norm_num),and_iff_right (by norm_num : (1 : ℝ)/4 < 1/2)]
  have he : 1 / √(1 - 2 * (1 / 4)) = √2 := by
    rw [show (1 : ℝ) - 2 * (1 / 4) = 2⁻¹ by norm_num,Real.sqrt_inv,one_div,inv_inv]
  rw [he]

theorem optimal_theorem3 {B : ℝ} (hB : 0 ≤ B) (C : ℝ) :
    RowSquareBound (torusVolume 2) B C ↔ 2 * B ^ 2 < 1 ∧ 1 / √(1 - 2 * B ^ 2) ≤ C :=
  fair.row_bound_iff hB

end Checks.Parity

end JabinWang
