import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import JabinWang.PeriodicProductRule
import JabinWang.VortexLog
import JabinWang.PeriodicWaves
import JabinWang.GradientKernel

/-!
# A bounded periodic potential with a logarithmic horizontal derivative
-/

namespace JabinWang
namespace LogSine

open MeasureTheory Set Real Vortex Waves
open scoped ENNReal NNReal ContDiff

noncomputable section

/-- Multiply the logarithmic stream by a smooth factor vanishing at its pole. -/
def potential (x : Cell 2) := stream x * sine 0 x

def regular (i : Fin 2) (x : Cell 2) := radial i x * sine 0 x

def singular (x : Cell 2) := stream x * cosine 0 x

def force (i : Fin 2) (x : Cell 2) := regular i x + if i = 0 then k * singular x else 0

theorem sine_centered (x : Cell 2) : sine 0 x = sin (displacement x 0 * k) := by
  have he : displacement x 0 = x 0 - ⌊x 0 + 1 / 2⌋ := by
    simp only [displacement, centered, Int.fract]
    ring
  rw [he, sub_mul, sine, k, sin_sub_int_mul_two_pi]

theorem sine_small (x : Cell 2) : |sine 0 x| ≤ |displacement x 0| * k := by
  rw [sine_centered]
  exact (abs_sin_le_abs (x := displacement x 0 * k)).trans_eq (by rw [abs_mul,abs_of_pos k_pos])

theorem radial_bound (i : Fin 2) (x : Cell 2) :
    |radial i x| * |displacement x 0| ≤ 1 := by
  let y := displacement x
  have hy : 0 ≤ squareRadius y := radius_nonneg _
  change |y i / squareRadius y| * |y 0| ≤ 1
  rw [abs_div, abs_of_nonneg hy, div_mul_eq_mul_div]
  rcases hy.eq_or_lt with hz | hz
  · simp [← hz]
  rw [div_le_one hz]
  fin_cases i
  · simp [squareRadius, ← sq]
    positivity
  · change |y 1| * |y 0| ≤ y 0 ^ 2 + y 1 ^ 2
    nlinarith [sq_nonneg (|y 1| - |y 0|), sq_abs (y 0), sq_abs (y 1)]

theorem regular_bound (i : Fin 2) (x : Cell 2) : |regular i x| ≤ k := by
  rw [regular, abs_mul]
  refine (mul_le_mul_of_nonneg_left (sine_small x) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left k_pos.le (radial_bound i x)

theorem potential_bound (x : Cell 2) : |potential x| ≤ 2 * k := by
  rw [potential, abs_mul, two_mul]
  refine (mul_le_mul_of_nonneg_right (stream_bound x) (abs_nonneg _)).trans ?_
  rw [add_mul, ← abs_mul, ← abs_mul]
  exact add_le_add (regular_bound 0 x) (regular_bound 1 x)

theorem potential_periodic (b : Fin 2 → ℤ) :
    Function.Periodic potential (fun j => (b j : ℝ)) :=
  fun x => congrArg₂ (· * ·) (stream_periodic b x) ((sine_test 0).2 b x)

theorem potential_measurable : Measurable potential :=
  stream_measurable.mul (sine_test 0).1.continuous.measurable

theorem potential_memLp : MemLp potential ∞ (torusVolume 2) :=
  memLp_top_of_bound potential_measurable.aestronglyMeasurable _ (ae_of_all _ potential_bound)

theorem potential_mem : NegSobolev (gradientDistribution potential) :=
  ⟨_, gradient_size potential_memLp⟩

theorem regular_lines (i j : Fin 2) : CoordinateL1 (regular i) j k :=
  CoordinateL1.of_bound _
    ((radial_lines i).measurable.mul (sine_test 0).1.continuous.measurable)
    (fun b x => congrArg₂ (· * ·) ((radial_lines i).periodic b x) ((sine_test 0).2 b x))
    (regular_bound i)

theorem singular_integrable : Integrable singular (torusVolume 2) :=
  (cosine_test 0).integrable_mul_right stream_integrable

theorem singular_periodic (b : Fin 2 → ℤ) :
    Function.Periodic singular (fun j => (b j : ℝ)) :=
  fun x => congrArg₂ (· * ·) (stream_periodic b x) ((cosine_test 0).2 b x)

theorem force_integrable (i : Fin 2) : Integrable (force i) (torusVolume 2) := by
  by_cases h : i = 0
  · simpa only [force, h, ↓reduceIte] using
      ((regular_lines (0 : Fin 2) 0).integrable.add (singular_integrable.const_mul k))
  rw [show force i = regular i by ext x; simp [force,h]]
  exact (regular_lines i 0).integrable

theorem force_periodic (i : Fin 2) (b : Fin 2 → ℤ) :
    Function.Periodic (force i) (fun j => (b j : ℝ)) := by
  intro x
  simp only [force, (regular_lines i 0).periodic b x, singular_periodic b x]

/-- The force is precisely the weak gradient of the bounded potential. -/
theorem weak_partial (i : Fin 2) : TorusPartial potential (force i) i := by
  have he : force i = fun x => radial i x * sine 0 x + stream x * cellPartial i (sine 0) x := by
    funext x
    by_cases h : i = 0
    · subst i
      simp [sine_partial, force, regular, singular]
      ring
    simp [sine_partial, force, regular, h, Ne.symm h]
  rw [he]
  exact (stream_partial i).mul_test stream_integrable (radial_lines i).integrable (sine_test 0)

theorem action (i : Fin 2) {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    gradientDistribution potential i φ = functionKernel force i φ :=
  (weak_partial i φ hφ).symm

end

end LogSine

end JabinWang
