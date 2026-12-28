import Checks.RowFailure
import JabinWang.BorelPartition
import JabinWang.Theorem4Density

/-!
# An infinite exceptional row is compatible with a sharp finite moment rate
-/

namespace JabinWang

open MeasureTheory Set Filter Function BorelRows
open scoped ENNReal Topology

namespace Checks.Spikes

open Empirical

noncomputable def atom (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem atom_measurable : Measurable atom :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

theorem atom_mean : ∫ x, atom x ∂uniform = 0 := by
  have h : ∀ᵐ x ∂uniform, x ≠ 0 := by simp [ae_iff]
  exact (integral_congr_ae (h.mono fun x hx =>
    show atom x = 0 from if_neg hx)).trans (integral_zero _ _)

theorem exact_rate (a : ℝ) : rate uniform (kernel a atom) = ‖a‖ₑ := by
  apply rate_of_constant
  have h : ∀ᵐ x ∂uniform, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h, (countable_range point).ae_notMem uniform] with x hx hx'
  apply le_antisymm
  · refine iSup_le fun z => ?_
    by_cases hz : z ∈ range point
    · simp [kernel, hz, atom, hx]
    by_cases he : x = z <;> simp [kernel, hz, Empirical.diagonal, he]
  · refine le_iSup_of_le x ?_
    simp [kernel, hx', Empirical.diagonal]

theorem small_gamma {a : ℝ} (ha : 0 ≤ a) (hs : theorem4Gamma a < 1) :
    gamma uniform (kernel a atom) < 1 := by
  rw [gamma, exact_rate, Real.enorm_eq_ofReal_abs, abs_of_nonneg ha,
    ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_one.mpr hs

/-- A nonzero diagonal, a genuinely unbounded row, and (25) at every
positive particle count. The example has no globally bounded rows estimate. -/
theorem exceptional :
    ∃ K : ℝ → ℝ → ℝ, Measurable (uncurry K) ∧ DoubleCentered uniform K ∧
      envelope K 0 = ⊤ ∧ gamma uniform K < 1 ∧
      ∀ N, 0 < N → 1 < partitionFunction uniform K N ∧
        partitionFunction uniform K N ≤ 2 / (1 - (gamma uniform K).toReal) := by
  let C : ℝ := 1600 ^ 2 + 36 * Real.exp 1 ^ 4
  have hC : 0 < C := by unfold C; positivity
  let a := 1 / (C + 1)
  have ha : 0 < a := by unfold a; positivity
  have hs : theorem4Gamma a < 1 := by
    change C * (1 / (C + 1)) ^ 2 < 1
    rw [div_pow, one_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hm := measurable a atom_measurable
  have hc := centered a atom_mean
  have hg := small_gamma ha.le hs
  refine ⟨kernel a atom, hm, hc, infinite_row a (by simp [atom]), hg, fun N hN =>
    ⟨?_, theorem4_empirical_borel hm hc hg hN⟩⟩
  rw [partition uniform a atom_measurable hN]
  exact Real.one_lt_exp_iff.mpr ha

end Checks.Spikes

end JabinWang
