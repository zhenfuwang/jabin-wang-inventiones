import JabinWang.ShearLargeViscosity
import Checks.ShearJoint

/-!
# Full convergence with a fixed compressible interaction
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


def logarithmic (N : ℕ) : ℝ := Real.log ((N:ℝ) + 1)

theorem logarithmic_limit : Tendsto logarithmic atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem logarithmic_pos (N : ℕ) (hn : 0 < N) : 0 < logarithmic N :=
  Real.log_pos (lt_add_of_pos_left _ (Nat.cast_pos.mpr hn))

/-- At b = 2 convergence extends to the full joint law despite
nonzero compression. At the critical exponent b = 5/2 the initial
laws also converge in total entropy but no solution exists. -/
theorem logarithmic_threshold {T : ℝ} (hT : 0 < T) :
    ¬ DivergenceFreeKernel interaction ∧ ¬ FieldMultiplier drift basis ∧
    (∃ ρ w, Family (fun N => tilted N 3 2) ρ w basis (profile 1 (5/2)) interaction T logarithmic ∧
      JointEntropyConvergence ρ w logarithmic T) ∧
    Tendsto (fun N => absoluteKL (base N 3) (tilted N 3 (5/2))) atTop (𝓝 0) ∧
    ∀ N, 0 < N → NoFlow (m := 3) basis drift interaction (tilted N 3 (5/2)) := by
  obtain ⟨hk,hd,hp⟩ := admissible_kernel
  have hb : 0 ≤ (5:ℝ)/2 := by norm_num
  have hb' : (5:ℝ)/2 < (↑(3:ℕ) : ℝ) := by norm_num
  have hm : 2 < 3 := by decide
  exact ⟨compressible,rough.1,tilted_large_viscosity hm (by norm_num : 0 ≤ (2:ℝ))
    (by norm_num) hb hb' one_pos (by norm_num) hT logarithmic_pos logarithmic_limit basis
    hk hd hp, tilted_total (by decide) hb hb',
    fun N hn => tilted_no_flow hn hm hb hb' hb hb' one_pos (by norm_num) basis hp⟩

end

end Checks.ShearBoundary

end JabinWang
