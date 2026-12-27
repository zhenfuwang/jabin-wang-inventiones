import Checks.LacunaryScale
import Checks.LacunaryProduct

/-!
# Entropy solutions with two errors of inverse square root order
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


namespace Slow

noncomputable def diffusivity (N : ℕ) := 1 + (1/8:ℝ)^cutoff N

noncomputable def law (T : ℝ) (N : ℕ) :=
  truncatedLaw T (diffusivity N) (cutoff N) N

noncomputable def error (T : ℝ) (N : ℕ) :=
  particleKL (torusVolume 2) (law T N 0) (density 1 0)

theorem positive (N : ℕ) : 0 < diffusivity N := by unfold diffusivity; positivity

theorem square (N : ℕ) : (1 - diffusivity N)^2 = 1 / scale N := by
  rw [diffusivity, sub_add_cancel_left, neg_sq, ← pow_mul, mul_comm (cutoff N), pow_mul,
    show ((1:ℝ)/8)^2 = 1/64 by norm_num, div_pow, one_pow, scale]

theorem solves (hT : 0 < T) (N : ℕ) :
    EntropySolution (law T N) shearBasis (shearField singularProfile) 0 lineKernel (diffusivity N) T ∧
    JointTraceContinuous (law T N) T ∧ ExchangeableOn (law T N) T :=
  ⟨truncated_solution hT (positive N) _ _, truncated_trace (positive N).le _ _ _,
    truncated_symmetric _ _ _ _⟩

variable {N : ℕ}

theorem error_bounds (hT : 0 ≤ T) (hN : 0 < N) :
    ENNReal.ofReal (1 / 128 / scale N) ≤ error T N ∧
      error T N ≤ ENNReal.ofReal (8 / 49 / scale N) := by
  rw [error, law, truncatedLaw_eq _ _ _ (left_mem_Icc.mpr hT)]
  exact ⟨initial_lower hN (positive N).le zero_le_one _, initial hN (positive N).le 1 _⟩

theorem order_of_error (hT : 0 ≤ T) (hN : 0 < N) :
    ENNReal.ofReal (1 / 128 / √N) ≤ error T N ∧
      error T N ≤ ENNReal.ofReal ((8 / 49 * 64) / √N) := by
  obtain ⟨ha,hb⟩ := scale_sqrt hN
  obtain ⟨hl,hu⟩ := error_bounds hT hN
  refine ⟨(ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
    (by norm_num) (scale_positive N) ha)).trans hl, hu.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_le_div_iff₀ (scale_positive N) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb.le (by norm_num : (0:ℝ) ≤ 8/49)).trans_eq
    (mul_assoc _ _ _).symm

/-- Neither input error admits an inverse particle count bound. -/
theorem beyond_rate (hT : 0 ≤ T) (S : ℝ) :
    ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (S / N) < error T N ∧
      S / N < (1 - diffusivity N)^2 := by
  filter_upwards [eventually_gt_atTop 0, beyond S] with N hn hs
  have hp := scale_positive N
  rw [square]
  exact ⟨((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hs).trans_le (error_bounds hT hn).1,
    hs.trans_le (div_le_div_of_nonneg_right (by norm_num) hp.le)⟩

end Slow

end Checks.Lacunary

end JabinWang
