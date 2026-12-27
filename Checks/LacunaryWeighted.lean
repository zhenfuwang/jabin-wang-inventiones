import Checks.LacunarySlow
import Checks.LacunaryFlux
import JabinWang.Theorem1W1Weighted
import JabinWang.Theorem1W1Law

/-!
# Growth of the observed block with two slowly decaying errors
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


namespace Slow

theorem scale_condition (hT : 0 ≤ T) : MarginalScale order 3 (error T) 1 diffusivity := by
  refine ⟨Eventually.of_forall order_positive, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ratio
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hs : scale N ≤ N := by
      have hu := scale_sq hn
      have hl : 1 ≤ scale N := one_le_pow₀ (by norm_num)
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (scale_positive N) hs
  · have hu := ENNReal.tendsto_ofReal (ratio.mul_const (8/49))
    rw [zero_mul, ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    refine (mul_le_mul_of_nonneg_left (error_bounds hT hn).2
      (zero_le ((order N : ℝ≥0∞)^3))).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · refine ratio.congr' (Eventually.of_forall fun N => ?_)
    dsimp only
    rw [square, ← mul_div_assoc, mul_one]

theorem selected_limit (hT : 0 < T) :
    Tendsto (fun N => (order N : ℝ≥0∞) * intervalKL (law T N) (density 1) T)
      atTop (𝓝 0) ∧
    Tendsto (fun N => intervalMarginalError (order N) (law T N) (density 1) T)
      atTop (𝓝 0) := by
  have he (N) (_hn : 0 < N) :
      EntropySolution (law T N) shearBasis (shearField singularProfile) 0 lineKernel
        (diffusivity N) T := (solves hT N).1
  obtain ⟨hu, hv⟩ := corollary1_w1_weighted hT zero_lt_one (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current 1).1 (reference zero_le_one T) (equation zero_le_one hT.le).compact
    he ((scale_condition hT.le).mono (by decide : 1 ≤ 3))
    (Eventually.of_forall fun N => (solves hT N).2.2)
  have ha : ∀ᶠ N in atTop, intervalKL (law T N) (density 1) T = essentialKL (law T N) (density 1) T ∧
      ∀ k, intervalMarginalError k (law T N) (density 1) T =
        essentialMarginalError k (law T N) (density 1) T := by
    filter_upwards [eventually_gt_atTop 0, (scale_condition hT.le).finite] with N hn hi
    obtain ⟨v, hr⟩ := theorem1_w1_uniform hT (by norm_num : (0:ℝ) < 1/2)
      (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
      (singularShear_current N).1 (reference zero_le_one T) (equation zero_le_one hT.le).compact
    obtain ⟨_, hq⟩ := hr.law hn zero_lt_one (positive N) (he N hn)
    exact hq.continuous_suprema hn hT hr.toReferenceVersion hi
      (continuous zero_le_one).continuousOn (solves hT N).2.1
  refine ⟨hu.congr' ?_, hv.congr' ?_⟩
  · exact ha.mono fun N hs => congrArg ((order N : ℝ≥0∞) * ·) hs.1.symm
  · exact ha.mono fun N hs => (hs.2 (order N)).symm

end Slow

end Checks.Lacunary

end JabinWang
