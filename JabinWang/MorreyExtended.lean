import JabinWang.MorreyTail

/-!
# Distributions of extended-valued suprema

The tail bound first rules out infinite values almost everywhere.
Linear moment growth of the real version then follows from the
weak high moment argument.
-/

namespace JabinWang.Morrey
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {a : X → ℝ≥0∞} {B : ℝ} {m : ℕ}

theorem extended_growth (ha : Measurable a) (hB : 0 < B) (hm : 2 ≤ m)
    (h : ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u →
      μ.real {x | ENNReal.ofReal u ≤ a x} ≤ (n * B/u) ^ (n*m)) :
    (∀ᵐ x ∂μ, a x ≠ ∞) ∧ LpGrowth μ (fun x => (a x).toReal) (2 * B) := by
  constructor
  · have he : Tendsto (fun u : ℝ => (B/u)^m) atTop (𝓝 0) := by
      have ht : Tendsto (fun u : ℝ => B/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa only [zero_pow (by omega : m ≠ 0)] using ht.pow m
    have hz : μ.real {x | a x = ∞} ≤ 0 := by
      refine ge_of_tendsto he ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hs : {x | a x = ∞} ⊆ {x | ENNReal.ofReal u ≤ a x} :=
        fun x hx => (show ENNReal.ofReal u ≤ ∞ from le_top).trans_eq (Eq.symm hx)
      simpa only [Nat.cast_one, one_mul] using (measureReal_mono hs).trans (h 1 one_pos u hu)
    have hzero : μ {x | a x = ∞} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hz measureReal_nonneg)
    simpa only [ae_iff, not_not] using hzero
  · apply LpGrowth.of_power_tail ha.ennreal_toReal hB hm
    intro n hn u hu
    refine (measureReal_mono ?_).trans (h n hn u hu)
    intro x hx
    change u ≤ |(a x).toReal| at hx
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at hx
    exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le

end JabinWang.Morrey
