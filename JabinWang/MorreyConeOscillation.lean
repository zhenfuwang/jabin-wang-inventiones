import JabinWang.MorreyConeMaximal

/-!
# A necessary growth rate for one-sided Morrey constants
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}

theorem representative_cone (n : ℕ) : representative (coneSum n) = coneSum n := by
  have hq : 1 ≤ nearExponent n := one_le_two.trans (two_lt_near n).le
  have hd : ((2 : ℕ) : ℝ) < nearExponent n := by simpa using two_lt_near n
  have h := (coneSum_w11 n).field_at hq hd (conePower_integrable (two_lt_near n).le le_rfl)
  exact Measure.eq_of_ae_eq h.agree h.continuous (coneSum_continuous n)

/-- For every possible anchor, one of the two fixed endpoints detects
at least half of the oscillation. -/
theorem cone_oscillation (n : ℕ) (x : Cell 2) :
    (n : ℝ) ≤ |coneSum n x - coneSum n 0| + |coneSum n x - coneSum n opposite| := by
  rw [abs_sub_comm (coneSum n x) (coneSum n 0)]
  refine le_trans ?_ (abs_sub_le (coneSum n 0) (coneSum n x) (coneSum n opposite))
  simp [coneSum_center,coneSum_opposite]

/-- Even allowing an exceptional set of first points, the constant for
2 ≤ q ≤ 2 + 1/(n+2) must be at least the square root of n divided by 1000. -/
theorem cone_cost (hn : 0 < n) (hl : 2 ≤ q) (hu : q ≤ nearExponent n) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂torusVolume 2, ∀ y,
      |coneSum n x - coneSum n y| ≤ C * ‖torusPoint (x-y)‖ *
        (maxPower q (coneSlope n) x).toReal ^ q⁻¹) :
    (n:ℝ) ≤ 1000000 * C ^ 2 := by
  obtain ⟨x,hx,hm⟩ := cone_anchor hn hl hu h
  have hb (y : Cell 2) : |coneSum n x - coneSum n y| ≤
      C * (1/2) * Real.sqrt (1000000 * (n:ℝ)) := by
    refine (hx y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (diameter_half _) hC) (cone_anchor_root hn hl hm)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
  have hi : (n : ℝ) ≤ C * Real.sqrt (1000000 * (n : ℝ)) :=
    (cone_oscillation n x).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg n) hi 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) from Nat.cast_pos.mpr hn)
  linarith only [hs]

end
end Morrey
end JabinWang
