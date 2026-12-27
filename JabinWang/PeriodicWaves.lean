import JabinWang.PeriodicParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A single sine and cosine mode on each coordinate circle
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} {f : Cell d → ℝ} {r : ℝ}

namespace Waves

open Real

def k : ℝ := 2 * π

theorem k_pos : 0 < k := by unfold k; positivity

def sine (i : Fin d) (x : Cell d) := sin (x i * k)

def cosine (i : Fin d) (x : Cell d) := cos (x i * k)

theorem sine_test (i : Fin d) : PeriodicTest (sine i) := by
  refine ⟨((contDiff_apply ℝ ℝ i).mul contDiff_const).sin, fun b x => ?_⟩
  simp only [sine, k, Pi.add_apply, add_mul, sin_add_int_mul_two_pi]

theorem cosine_test (i : Fin d) : PeriodicTest (cosine i) := by
  refine ⟨((contDiff_apply ℝ ℝ i).mul contDiff_const).cos, fun b x => ?_⟩
  simp only [cosine, k, Pi.add_apply, add_mul, cos_add_int_mul_two_pi]

theorem sine_bound (i : Fin d) (x : Cell d) : |sine i x| ≤ 1 := abs_sin_le_one _

theorem cosine_bound (i : Fin d) (x : Cell d) : |cosine i x| ≤ 1 := abs_cos_le_one _

theorem unit (i : Fin d) (x : Cell d) : sine i x ^ 2 + cosine i x ^ 2 = 1 :=
  sin_sq_add_cos_sq _

theorem sine_partial (i j : Fin d) (x : Cell d) :
    cellPartial j (sine i) x = if i = j then k * cosine i x else 0 := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul_const k).sin
  rw [cellPartial, show fderiv ℝ (sine i) x = _ from hd.fderiv]
  by_cases h : i = j
  · subst j
    simp [cosine, mul_comm]
  simp [h]

theorem cosine_partial (i j : Fin d) (x : Cell d) :
    cellPartial j (cosine i) x = if i = j then -k * sine i x else 0 := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul_const k).cos
  rw [cellPartial, show fderiv ℝ (cosine i) x = _ from hd.fderiv]
  by_cases h : i = j
  · subst j
    simp [sine, mul_comm]
  simp [h]

theorem sine_mean (i : Fin d) : (∫ x, sine i x ∂torusVolume d) = 0 := by
  have h := (cosine_test i).integral_partial i
  simp only [cosine_partial, ↓reduceIte, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr k_pos.ne')

theorem cosine_mean (i : Fin d) : (∫ x, cosine i x ∂torusVolume d) = 0 := by
  have h := (sine_test i).integral_partial i
  simp only [sine_partial, ↓reduceIte, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left k_pos.ne'

end Waves

end

end JabinWang
