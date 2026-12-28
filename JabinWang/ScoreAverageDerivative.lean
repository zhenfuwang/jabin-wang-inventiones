import JabinWang.ScoreAverage
import JabinWang.ScoreJensen

/-!
# The gradient of a smoothed density as a weighted score average
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

namespace ScoreSmoothing

def shifted (p : Cell d → ℝ) (k : ℕ) (ε : ℝ) (x : Cell d) :=
  smoothSeq volume p k x + ε

theorem shifted_lower (hw : TorusW11 p s) (h0 : ∀ᵐ x ∂torusVolume d, 0 ≤ p x)
    (k : ℕ) (ε : ℝ) (x : Cell d) : ε ≤ shifted p k ε x :=
  le_add_of_nonneg_left (smooth_nonneg hw h0 k x)

theorem shifted_partial (hw : TorusW11 p s) (k : ℕ) (ε : ℝ) (j : Fin d) (x : Cell d) :
    cellPartial j (shifted p k ε) x = average k (s j) x := by
  unfold cellPartial shifted
  rw [fderiv_add_const,(hw.cover_partial j).smoothSeq hw.locally_integrable,
    smooth_eq (hw.integrable_grad j) (hw.periodic_grad j)]

theorem first_moment (hw : TorusW11 p (fun j y => p y * s j y))
    (h0 : ∀ᵐ y ∂torusVolume d, 0 ≤ p y) (he : 0 < ε) (k : ℕ) (x : Cell d) :
    shifted p k ε x * scoreSum (spatialScore (shifted p k ε)) x ≤
      average k (fun y => p y * scoreSum s y) x := by
  have hp := he.trans_le (shifted_lower hw h0 k ε x)
  have h (j : Fin d) : Integrable (fun y =>
      |torusMollifier d k (y-x) * (p y * s j y)|) (torusVolume d) :=
    (average_input (hw.integrable_grad j) k x).abs
  rw [scoreSum,Finset.mul_sum,average]
  refine le_trans ?_ (le_of_eq (b := ∫ y, torusMollifier d k (y-x) * (p y * scoreSum s y)
    ∂torusVolume d) (a := ∫ y, ∑ j, |torusMollifier d k (y-x) * (p y * s j y)|
    ∂torusVolume d) ?_)
  · rw [integral_finset_sum _ fun j _ => h j]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [spatialScore,abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne',
      shifted_partial hw,average]
    exact abs_integral_le_integral_abs
  · apply integral_congr_ae
    filter_upwards [h0] with y hy
    simp only [abs_mul,abs_of_nonneg (kernel_nonneg _ _),abs_of_nonneg hy,
      scoreSum,Finset.mul_sum]

end ScoreSmoothing

end
end Inviscid
end JabinWang
