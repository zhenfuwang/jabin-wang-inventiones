import Checks.RepulsiveCosine
import JabinWang.SmoothPair

/-!
# A unit test depending on both observed positions

The test measures the vertical displacement. Its first-position
gradient has length at most one and attains this bound.
-/

namespace JabinWang.Checks
open MeasureTheory Set Real

noncomputable def verticalMode (x : Cell 2) := cosinePotential 1 x / (2 * π)

noncomputable def pairMode (x : Fin 2 → Cell 2) := verticalMode (x 0 - x 1)

theorem verticalMode_test : PeriodicTest verticalMode :=
  ⟨(cosine_pair (1 : Fin 2)).test.1.div_const _, fun b x =>
    congrArg (· / (2 * π)) ((cosine_pair (1 : Fin 2)).test.2 b x)⟩

theorem pairMode_test : JointPeriodicTest pairMode := by
  apply joint_of_periodic (verticalMode_test.1.comp
    ((contDiff_apply ℝ (Cell 2) 0).sub (contDiff_apply ℝ (Cell 2) 1)))
  intro a x
  have he : (x 0 + fun j => (a 0 j : ℝ)) - (x 1 + fun j => (a 1 j : ℝ)) =
      (x 0 - x 1) + fun j => ((a 0 j - a 1 j : ℤ) : ℝ) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [Pi.add_apply, Function.comp_apply, he]
  exact verticalMode_test.2 (fun j => a 0 j - a 1 j) _

theorem pairMode_bound (x) : |pairMode x| ≤ 1 := by
  rw [pairMode, verticalMode, abs_div, abs_of_pos (show 0 < 2 * π by positivity)]
  exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans (by linarith [two_le_pi])) (by positivity)

theorem pairMode_partial (x : Fin 2 → Cell 2) (j : Fin 2) :
    jointPartial 0 j pairMode x =
      if j = 1 then -Real.sin ((x 0 1 - x 1 1) * (2 * π)) else 0 := by
  have h (i : Fin 2) := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (x i)).comp x
    (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have hd := (((h 0).sub (h 1)).mul_const (2 * π)).cos.mul_const (2 * π)⁻¹
  rw [jointPartial, show fderiv ℝ pairMode x = _ from hd.fderiv]
  fin_cases j <;> simp
  field_simp

theorem pairMode_gradient (x) : ∑ j, jointPartial 0 j pairMode x ^ 2 ≤ 1 := by
  simp only [Fin.sum_univ_two, pairMode_partial, show (0 : Fin 2) ≠ 1 by decide, if_false,
    if_true, zero_pow (by decide : 2 ≠ 0), zero_add, neg_sq]
  exact Real.sin_sq_le_one _

theorem pairMode_unit :
    PairSobolev (fun _ x => pairMode x) (fun j _ x => jointPartial 0 j pairMode x)
      (fun _ => 1) 1 := by
  simpa only [one_mul, abs_one] using pairMode_test.pair_sobolev pairMode_bound
    pairMode_gradient (t := 1) (c := fun _ => 1) measurable_const
    (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) 1)) _) (by simp)

end JabinWang.Checks
