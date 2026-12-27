import JabinWang.MorreyRealLocal

/-!
# The centered Hardy–Littlewood maximal function on the periodic cover

The balls of the sup norm on the cover are cubes. Their volume is
(2r)^d. The proof of Lemma 5 only uses the averages at a discrete
set of radii, all of which occur in the full centered supremum.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Real
open scoped ENNReal

variable {d : ℕ} {q : ℝ} {G f : Cell d → ℝ} {x : Cell d}

noncomputable def centeredAverage (g : Cell d → ℝ) (x : Cell d) (r : ℝ) : ℝ :=
  (∫ y in closedBall x r, |g y|) / volume.real (closedBall x r)

noncomputable def centeredMaximal (g : Cell d → ℝ) (x : Cell d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal (centeredAverage g x r)

noncomputable def maxPower (q : ℝ) (G : Cell d → ℝ) :=
  centeredMaximal (fun y => |G y| ^ q)

theorem centered_volume (x : Cell d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = (2*r)^d := by
  rw [Measure.real, Real.volume_pi_closedBall x hr, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

theorem cost_le_maxPower (hq : 0 < q) (hx : maxPower q G x ≠ ∞) (k : ℕ) :
    costAt q G x k ≤ (((8 : ℝ)^d) ^ q⁻¹ * (maxPower q G x).toReal ^ q⁻¹) ^ q *
      radius d k ^ d := by
  have hr : 0 < 4 * radius d k := mul_pos (by norm_num) (radius_pos _ _)
  have he : centeredAverage (fun y => |G y| ^ q) x (4 * radius d k) ≤
      (maxPower q G x).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hx).mp
    exact le_iSup₂_of_le _ hr le_rfl
  rw [centeredAverage, centered_volume x hr.le, div_le_iff₀ (by positivity)] at he
  simp only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] at he
  refine he.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) hq.ne',
    Real.rpow_inv_rpow ENNReal.toReal_nonneg hq.ne', show (2:ℝ) * (4 * radius d k) =
    8 * radius d k by ring, mul_pow]
  ring

noncomputable def morreyConstant (d : ℕ) (q : ℝ) :=
  localFactor d q * 2^(d+1) * ((8 : ℝ)^d) ^ q⁻¹

theorem morreyConstant_nonneg (hq : (d : ℝ) < q) : 0 ≤ morreyConstant d q := by
  have hl := localFactor_nonneg hq
  unfold morreyConstant
  positivity

theorem WeakFieldAt.centered (h : WeakFieldAt q f G)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hx : maxPower q G x ≠ ∞) (y : Cell d) :
    |representative f x - representative f y| ≤
      morreyConstant d q * ‖torusPoint (x-y)‖ * (maxPower q G x).toReal ^ q⁻¹ := by
  refine (h.slope hp (by positivity) (cost_le_maxPower h.pos hx) y).trans_eq ?_
  unfold morreyConstant
  ring

end JabinWang.Morrey
