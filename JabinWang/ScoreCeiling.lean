import JabinWang.WeightedScoreSlice

/-!
# An upper density bound from a weighted score moment
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

/-- A coarse upper bound using the root of order d + 1. -/
def densityCeiling (d : ℕ) (G : ℝ) :=
  (3 + oscillationFactor d * (11 ^ d * G)) ^ (d + 1)

theorem densityCeiling_nonneg (d : ℕ) (hG : 0 ≤ G) : 0 ≤ densityCeiling d G := by
  have ho := oscillationFactor_nonneg d
  unfold densityCeiling
  positivity

namespace ScoreSmoothing

theorem frac_norm (x : Cell d) : ‖fracCell x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [fracCell,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

theorem frac_dist (x y : Cell d) : dist (fracCell x) (fracCell y) ≤ 1 := by
  rw [dist_eq_norm_sub]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp only [Pi.sub_apply,fracCell,Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [Int.fract_nonneg (x i), Int.fract_lt_one (y i)]
  · linarith only [Int.fract_nonneg (y i), Int.fract_lt_one (x i)]

theorem anchor_le (hp : CellLipschitz p) (hm : (∫ x, p x ∂torusVolume d) = 1) :
    ∃ x, p x ≤ 2 := by
  by_contra! ht
  have h := integral_mono (integrable_const (2:ℝ)) hp.w11.integrable (fun x => (ht x).le)
  norm_num [hm] at h

theorem ceiling_of_anchor (hp : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (hG : 0 ≤ G) (hs : ScoreGrowth (law p) (spatialScore p) G)
    {y : Cell d} (hy : p y ≤ 3) (x : Cell d) : p x ≤ densityCeiling d G := by
  have h := root_oscillation (k := 0) hp hc hl hG hs le_rfl (frac_norm x)
    ((frac_dist x y).trans_eq (radius_zero d).symm)
  rw [periodic_fracCell hp.1,periodic_fracCell hp.1,pow_zero,div_one] at h
  have hb : orderRoot (d+1) (p y) ≤ 3 := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by norm_num)
    rw [orderRoot_pow (Nat.succ_pos _) (hc.trans_le (hl y))]
    exact hy.trans (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
  have ht : orderRoot (d+1) (p x) ≤ 3 + oscillationFactor d * (11 ^ d * G) := by
    linarith only [(abs_le.mp h).2,hb]
  have hu := pow_le_pow_left₀ (orderRoot_pos _ _).le ht (d+1)
  rwa [orderRoot_pow (Nat.succ_pos d) (hc.trans_le (hl x))] at hu

end ScoreSmoothing

end
end Inviscid
end JabinWang
