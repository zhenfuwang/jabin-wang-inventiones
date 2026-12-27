import Checks.PairMode
import Checks.IncompressibleEnergy
import JabinWang.Proposition1Ten
import JabinWang.UniformPair

/-!
# A nonzero interaction integral in (10)

The line measure sees the value of the cosine at zero. Its compensating
area measure sees the mean, which vanishes. This tests the sign, the
normalization and both vector components with a genuinely singular force.
-/

namespace JabinWang.Checks
open MeasureTheory Set Real
open scoped ENNReal

theorem verticalMode_action (i : Fin 2) :
    lineKernel i verticalMode = if i = 0 then 1 / (2 * π) else 0 := by
  have hm : ∫ x, cosinePotential (1 : Fin 2) x ∂torusVolume 2 = 0 := by
    simpa [repulsiveCosine, integral_neg] using repulsive_mean (1 : Fin 2)
  have he (x : ℝ) : verticalMode (MeasurableEquiv.finTwoArrow.symm (x, 0)) =
      1 / (2 * π) := by simp [verticalMode, cosinePotential]
  have hz : ∫ x, verticalMode x ∂torusVolume 2 = 0 := by
    unfold verticalMode
    rw [integral_div, hm, zero_div]
  simp only [lineKernel, he, hz]
  simp

variable {N : ℕ}

theorem lineKernel_pair_value (a : Fin 2 ↪ Fin N) (i : Fin 2) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    pairKernelAction (marginalLaw p 1 a) (fun _ x => pairMode x) lineKernel i =
      if i = 0 then 1 / (2 * π) else 0 := by
  simpa [pairMode, verticalMode_action] using
    pairKernelAction_uniform a 1 verticalMode_test lineKernel_mem lineKernel_solenoidal.div_mem
      i (c := fun _ => 1) (integrable_const _)

theorem lineKernel_ten (a : Fin 2 ↪ Fin N) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let ν := marginalLaw p 1 a
    let φ := fun (_ : ℝ) x => pairMode x
    PairProduct ν φ lineKernel ∧ pairKernelNorm ν φ lineKernel = 1 / (2 * π) ∧
      0 < pairKernelNorm ν φ lineKernel ∧
      1 / frobeniusNegativeNorm lineKernel * pairKernelNorm ν φ lineKernel ≤ 2 := by
  intro p ν φ
  have hn : 0 < N := (Nat.zero_le _).trans_lt (a 0).isLt
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hw := (lineKernel_theorem1 hn zero_lt_one zero_lt_one).2.2.1
  have hi : absoluteKL (Measure.pi fun _ => torusVolume 2) (p 0) ≠ ∞ := by
    simp [absoluteKL, densityKL, p]
  have he : ExchangeableOn p 1 := ae_of_all _ fun _ _ => ae_eq_refl _
  obtain ⟨hp, _, hb⟩ := proposition1_ten zero_lt_one zero_lt_one le_rfl e
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current N).1 hi
    ⟨0, hw.toCompactEntropySolution⟩ he pairMode_unit (s := 1) (right_mem_Icc.mpr zero_le_one) a
  have hv : pairKernelNorm ν φ lineKernel = 1 / (2 * π) := by
    unfold pairKernelNorm ν φ p
    simp [lineKernel_pair_value]
    exact Real.sqrt_sq (by positivity)
  refine ⟨hp, hv, hv.symm ▸ (by positivity), ?_⟩
  simpa [p, ν, φ, lineKernel_solenoidal.frobenius_zero, divergenceSize, one_add_one_eq_two] using hb

end JabinWang.Checks
