import JabinWang.TaylorGreenDecay

/-!
# The exact distinguishing Fourier moment of a Taylor–Green density
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


def mode (x : Cell 2) := Waves.sine 0 x * Waves.sine 1 x

theorem mode_test : PeriodicTest mode := by
  have h := Waves.sine_test (0 : Fin 2)
  have g := Waves.sine_test (1 : Fin 2)
  exact ⟨h.1.mul g.1,fun b x => by rw [mode, mode, h.2 b x, g.2 b x]⟩

theorem mode_bound (x : Cell 2) : |mode x| ≤ 1 := by
  rw [mode, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Waves.sine_bound 1 x)).trans
    (Waves.sine_bound 0 x)

private theorem squared_test {u : Cell 2 → ℝ} (h : PeriodicTest u) :
    PeriodicTest (fun x => u x ^ 2) :=
  ⟨h.1.pow 2, fun b x => congrArg (fun y : ℝ => y ^ 2) (h.2 b x)⟩

private theorem shift_sine {x a : Cell 2} {j : Fin 2} (ha : a j = 1/4) :
    Waves.sine j (x + a) ^ 2 = 1 - Waves.sine j x ^ 2 := by
  simp only [Waves.sine, Pi.add_apply, ha, Waves.k,
    show (x j + 1/4) * (2 * Real.pi) = x j * (2 * Real.pi) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]
  linarith [Real.sin_sq_add_cos_sq (x j * (2 * Real.pi))]

theorem sine_second_moment (j : Fin 2) :
    (∫ x, Waves.sine j x ^ 2 ∂torusVolume 2) = 1/2 := by
  have hs := squared_test (Waves.sine_test j)
  have h := integral_cell_shift hs.2 center
  simp_rw [shift_sine (a := center) (j := j) rfl] at h
  rw [integral_sub (integrable_const 1) hs.integrable] at h
  simp at h
  linarith

theorem mode_second_moment : (∫ x, mode x ^ 2 ∂torusVolume 2) = 1/4 := by
  have hs := squared_test mode_test
  let a : Cell 2 := Pi.single 0 (1/4)
  have he (x : Cell 2) : mode (x + a) ^ 2 = Waves.sine 1 x ^ 2 - mode x ^ 2 := by
    have hu : Waves.sine 1 (x + a) = Waves.sine 1 x := by simp [Waves.sine,a]
    rw [mode, mode, mul_pow, mul_pow, shift_sine (show a 0 = 1/4 by simp [a]), hu]
    ring
  have h := integral_cell_shift hs.2 a
  simp_rw [he] at h
  rw [integral_sub (squared_test (Waves.sine_test 1)).integrable hs.integrable,
    sine_second_moment] at h
  linarith

theorem mode_mean : (∫ x, mode x ∂torusVolume 2) = 0 := by
  have hm := mass 0 0
  have he (x) : density 0 0 x = 1 + mode x / 2 := initial 0 x
  simp_rw [he] at hm
  rw [integral_add (integrable_const _) (mode_test.integrable.div_const 2), integral_div] at hm
  simp at hm
  linarith

theorem expectation (σ t : ℝ) :
    (∫ x, density σ t x * mode x ∂torusVolume 2) = amplitude σ (t,center) / 8 := by
  have he (x) : density σ t x * mode x =
      mode x + (amplitude σ (t,center) / 2) * mode x ^ 2 := by
    rw [density_eq]
    change (1 + amplitude σ (t,center) * mode x / 2) * mode x = _
    ring
  simp_rw [he]
  rw [integral_add mode_test.integrable ((squared_test mode_test).integrable.const_mul _),
    integral_const_mul, mode_mean, mode_second_moment]
  ring

end

end TaylorGreen

end JabinWang
