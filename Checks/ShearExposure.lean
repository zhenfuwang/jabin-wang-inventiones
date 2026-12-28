import JabinWang.ShearUnitTime
import Checks.ShearSharp

/-!
# The critical heat integral for the four-dimensional shear
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T σ b : ℝ}

theorem exposure (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hb : 0 ≤ b) (hb' : b < 3) :
    Admissible (initial N 3 b) (profile 1 (5/2)) σ T ↔ b < 5 / 2 := by
  have hd : b < (↑(3:ℕ) : ℝ) := by simpa using hb'
  have ha : (5:ℝ) / 2 < (↑(3:ℕ) : ℝ) := by norm_num
  have hm : 0 < 3 := by decide
  have hf := (initial_finite hN hm hb hd).1
  have hi : Integrable (profile 1 (5/2)) (torusVolume 3) :=
    (power_integrable hm ha).const_mul (1 : ℝ)
  rw [admissible_iff hσ hT hf.nonneg hf.mass hi]
  obtain ⟨ρ,w,h⟩ := initial_heat_flow hN hm hb hd one_pos one_pos le_rfl basis
  have hl := lifted_iff h (profile_divergence hm ha basis.orthonormal 1)
    NegSobolev.zero DivergenceFreeKernel.zero (parallel_zero 3)
    (profile_measurable 3 1 (5/2)) hi
  have hr := sharp (by decide : 2 < 3) hb hd h (by norm_num) ha one_pos
    NegSobolev.zero DivergenceFreeKernel.zero (parallel_zero 3)
  refine hl.symm.trans (hr.1.trans ?_)
  push_cast
  constructor <;> intro <;> linarith

/-- Unit-scale admissibility separates two exchangeable laws with
infinite initial speed for the same drift. -/
theorem distinct (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) :
    Admissible (milder N) (profile 1 (5/2)) σ T ∧
    ¬ Admissible (data N) (profile 1 (5/2)) σ T :=
  ⟨(exposure (b := 2) hN hT hσ (by norm_num) (by norm_num)).mpr (by norm_num),
    fun h => lt_irrefl _ ((exposure (b := 5/2) hN hT hσ (by norm_num) (by norm_num)).mp h)⟩

end

end Checks.ShearBoundary

end JabinWang
