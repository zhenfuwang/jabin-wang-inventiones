import JabinWang.GreenImages

/-!
# The square-lattice velocity profile and its two periods
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open scoped Topology Real

noncomputable section

variable {z : ℂ}

private theorem tail_shift (hz : -(3/4) ≤ z.im) :
    tail z = line (z + I) + π * I + tail (z + I) := by
  rw [tail, (image_summable hz).tsum_eq_zero_add]
  congr 1
  · simp [imageTerm, up]
  · refine tsum_congr fun n => ?_
    have e : up (n + 1) z = up n (z + I) := by unfold up; push_cast; ring
    rw [imageTerm, e, imageTerm]

theorem tail_add_one (z : ℂ) : tail (z + 1) = tail z := by
  refine tsum_congr fun n => ?_
  have e : up n (z + 1) = up n z + 1 := by unfold up; ring
  rw [imageTerm, e, line_add_one, imageTerm]

/-- The holomorphic part of the correction near the closed centered square. -/
def regular (z : ℂ) := (line z - z⁻¹) + (tail z - tail (-z))

theorem analyticAt_regular (hz : ‖z‖ < 3/4) : AnalyticAt ℂ regular z := by
  obtain ⟨a, b⟩ := abs_lt.mp ((abs_im_le_norm z).trans_lt hz)
  have h : -(3/4) < (-z).im := by simpa using b
  exact (analyticAt_regularLine (by linarith : ‖z‖ < 1)).add
    ((analyticAt_tail a).sub ((analyticAt_tail h).comp analyticAt_id.neg))

def background (z : ℂ) : ℂ := 2 * π * I * z.im

/-- The affine term compensates exactly for the change under a vertical shift. -/
def profile (z : ℂ) : ℂ := line z + (tail z - tail (-z)) + background z

theorem profile_split (z : ℂ) : profile z = z⁻¹ + (regular z + background z) := by
  unfold profile regular
  ring

theorem profile_neg (z : ℂ) : profile (-z) = -profile z := by
  simp only [profile, line_neg, neg_neg, background, neg_im, ofReal_neg]
  ring

theorem profile_add_one (z : ℂ) : profile (z + 1) = profile z := by
  have he : tail (-(z + 1)) = tail (-z) := by
    rw [← tail_add_one (-(z + 1)), show -(z + 1) + 1 = -z by ring]
  unfold profile
  rw [line_add_one, tail_add_one, he]
  simp [background]

theorem profile_add_I (ha : -(3/4) ≤ z.im) (hb : z.im ≤ -(1/4)) :
    profile (z + I) = profile z := by
  have hs := tail_shift ha
  have ht := tail_shift (z := -(z + I)) (by simp; linarith)
  rw [show -(z + I) + I = -z by ring, line_neg] at ht
  unfold profile background
  rw [hs, ht, add_im, I_im, ofReal_add, ofReal_one]
  ring

theorem correction_neg (z : ℂ) : regular (-z) + background (-z) =
    -(regular z + background z) := by
  have h := profile_neg z
  rw [profile_split, profile_split, inv_neg] at h
  exact add_left_cancel (a := -z⁻¹) (h.trans (neg_add _ _))

end

end SquareGreen

end JabinWang
