import JabinWang.MorreyLocal
import JabinWang.MorreyMaximal
import JabinWang.InviscidSlopeSup

/-!
# Distribution of the one-sided slope in Lemma 5

The supremum over a countable dense set can only exceed a threshold
if a local average at some radius is large. The common majorant for
the coordinate derivatives allows one covering argument for the
whole score vector.
-/

namespace JabinWang.Morrey
open MeasureTheory Set Inviscid PeriodicGrowth
open scoped ENNReal

variable {d : ℕ} {f : Fin d → Cell d → ℝ} {G : Cell d → ℝ} {B : ℝ}

noncomputable def slopes (f : Fin d → Cell d → ℝ) :=
  upperSlope (fun j => representative (f j))

structure VectorField (f : Fin d → Cell d → ℝ) (G : Cell d → ℝ) : Prop where
  periodic : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (f j) (fun k => (b k : ℝ))
  field : ∀ j, WeakField (f j) G

noncomputable def scaleFactor (d : ℕ) := 8 * (slopeFactor d + 1)

theorem scaleFactor_pos (d : ℕ) : 0 < scaleFactor d := by
  have hu := slopeFactor_nonneg d
  unfold scaleFactor
  positivity

noncomputable def weakConstant (d : ℕ) (B : ℝ) :=
  scaleFactor d * coverFactor d * (2 * (d+1)) * (B+1)

theorem weakConstant_pos (d : ℕ) (hB : 0 ≤ B) : 0 < weakConstant d B := by
  have ht := scaleFactor_pos d
  have hc := zero_lt_one.trans_le (coverFactor_one d)
  unfold weakConstant
  positivity

theorem VectorField.large_ball (h : VectorField f G) {x : Cell d} {u : ℝ} (hu : 0 < u)
    (hx : ENNReal.ofReal u ≤ slopes f x) :
    ∃ k, (8 * (u / scaleFactor d)) ^ (d+1) * radius d k ^ d ≤ localCost G x k := by
  let M := 8 * (u / scaleFactor d)
  have hM := mul_pos (by norm_num : (0:ℝ) < 8) (div_pos hu (scaleFactor_pos d))
  by_contra! hc
  have hb : slopes f x ≤ ENNReal.ofReal (slopeFactor d * M) :=
    upperSlope_le (mul_nonneg (slopeFactor_nonneg d) hM.le)
      fun y j => (h.field j).slope (h.periodic j) hM.le (fun k => (hc k).le) y
  have ht := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (slopeFactor_nonneg d) hM.le)).mp
    (hx.trans hb)
  have he : (slopeFactor d + 1) * M = u := by
    rw [show (slopeFactor d + 1) * M = scaleFactor d * (u / scaleFactor d) by
      unfold M scaleFactor
      ring]
    exact mul_div_cancel₀ _ (scaleFactor_pos d).ne'
  change 0 < M at hM
  change u ≤ slopeFactor d * M at ht
  linarith

theorem VectorField.distribution (h : VectorField f G) (hg : PeriodicGrowth G B)
    (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 < u) :
    (torusVolume d).real {x | ENNReal.ofReal u ≤ slopes f x} ≤
      (n * weakConstant d B / u) ^ (n * (2*(d+1))) := by
  have ht := scaleFactor_pos d
  have hc := zero_lt_one.trans_le (coverFactor_one d)
  have hB := hg.nonneg
  have ha := hg.distribution (S := {x | ENNReal.ofReal u ≤ slopes f x})
    (m := 2*n) (by positivity) (div_pos hu ht) (fun _ hx => h.large_ball hu hx)
  rw [show n*(2*(d+1)) = (d+1)*(2*n) by ring]
  refine ha.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have he : coverFactor d * (((d+1)*(2*n) : ℕ) : ℝ) * B / (u / scaleFactor d) =
      n * (scaleFactor d * coverFactor d * (2 * (d+1)) * B) / u := by
    push_cast
    rw [div_div_eq_mul_div]
    ring
  rw [he, weakConstant]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end JabinWang.Morrey
