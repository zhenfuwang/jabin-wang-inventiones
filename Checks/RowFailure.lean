import Checks.RowSpikes
import JabinWang.BorelUniformRate

/-!
# Why an unbounded real supremum would invalidate Theorem 4
-/

namespace JabinWang

open MeasureTheory Set Filter Function BorelRows
open scoped ENNReal Topology

namespace Checks.Spikes

open Empirical

/-- Lebesgue probability on the half-open unit interval. -/
noncomputable def uniform : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

instance : NoAtoms uniform := by unfold uniform; infer_instance

noncomputable def slope (x : ℝ) : ℝ := x - 1 / 2

theorem slope_mean : ∫ x, slope x ∂uniform = 0 := by
  have h : ∫ x, x ∂uniform = 1 / 2 := by
    rw [uniform, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  have hi : Integrable (fun x => x) uniform := Integrable.of_integral_ne_zero (by rw [h]; norm_num)
  unfold slope
  rw [integral_sub hi (integrable_const _), h, integral_const]
  simp [Measure.real]

theorem slope_infinite (a : ℝ) :
    envelope (kernel a slope) =ᵐ[uniform] fun _ => ⊤ := by
  have h : ∀ᵐ x ∂uniform, x ≠ (1 : ℝ) / 2 := by simp [ae_iff]
  exact h.mono fun _ hx => infinite_row a (f := slope) (sub_ne_zero.mpr hx)

/-- The kernel vanishes almost everywhere for the product law and is doubly
centered. Its real supremum in Lean defaults to zero on unbounded rows.
Substituting that value in (25) would give a false bound for every N. -/
theorem failure :
    let K := kernel 2 slope
    Measurable (uncurry K) ∧ DoubleCentered uniform K ∧
    uncurry K =ᵐ[uniform.prod uniform] (fun _ => 0) ∧
    gamma uniform K = ⊤ ∧ lpRate uniform (rowSup K) = 0 ∧
    ∀ N, 0 < N → 2 / (1 - theorem4Gamma (lpRate uniform (rowSup K)).toReal) <
      partitionFunction uniform K N := by
  have hm : Measurable slope := measurable_id.sub_const _
  have he : rowSup (kernel 2 slope) =ᵐ[uniform] (0 : ℝ → ℝ) := by
    filter_upwards [slope_infinite 2] with x hx
    rw [← toReal_envelope, hx, ENNReal.toReal_top, Pi.zero_apply]
  have h0 : lpRate uniform (rowSup (kernel 2 slope)) = 0 := by
    unfold lpRate
    simp [eLpNorm_congr_ae he]
  refine ⟨measurable 2 hm, centered 2 slope_mean, (invisible uniform 2 slope).trans
    (diagonal_partition uniform 2 (N := 1) one_pos).1, ?_, h0, ?_⟩
  · rw [gamma, rate_of_constant (slope_infinite 2), ENNReal.top_pow (by norm_num),
      ENNReal.mul_top (by positivity)]
  · intro N hN
    rw [h0, partition uniform 2 hm hN]
    norm_num [theorem4Gamma]
    exact lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp 2)

end Checks.Spikes

end JabinWang
