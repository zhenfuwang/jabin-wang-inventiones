import JabinWang.PeriodicWaves
import JabinWang.TorusRegularity
import JabinWang.InviscidRepresentative

/-!
# Orthogonal vertical modes at geometrically separated frequencies
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


noncomputable def frequency (n : ℕ) : ℝ := 4 ^ n * (2 * π)

noncomputable def wave (n : ℕ) (x : Cell 2) := cos (x 1 * frequency n)

noncomputable def sine (n : ℕ) (x : Cell 2) := sin (x 1 * frequency n)

theorem frequency_pos (n : ℕ) : 0 < frequency n := by unfold frequency; positivity

theorem frequency_strict : StrictMono frequency :=
  fun _ _ h => mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) h) (by positivity)

theorem phase (b : Fin 2 → ℤ) (x : Cell 2) (n : ℕ) :
    (x 1 + (b 1 : ℝ)) * frequency n =
      x 1 * frequency n + ((b 1 * 4 ^ n : ℤ) : ℝ) * (2 * π) := by
  unfold frequency
  push_cast
  ring

theorem test (n : ℕ) : PeriodicTest (wave n) := by
  refine ⟨((contDiff_apply ℝ ℝ 1).mul contDiff_const).cos, fun b x => ?_⟩
  simp only [wave, Pi.add_apply, phase b x n, cos_add_int_mul_two_pi]

theorem sine_test (n : ℕ) : PeriodicTest (sine n) := by
  refine ⟨((contDiff_apply ℝ ℝ 1).mul contDiff_const).sin, fun b x => ?_⟩
  simp only [sine, Pi.add_apply, phase b x n, sin_add_int_mul_two_pi]

theorem wave_partial (n : ℕ) (j : Fin 2) (x : Cell 2) :
    cellPartial j (wave n) x = if 1 = j then -frequency n * sine n x else 0 := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) 1 x).mul_const (frequency n)).cos
  rw [cellPartial, show fderiv ℝ (wave n) x = _ from hd.fderiv]
  by_cases h : 1 = j
  · subst j
    simp [sine, mul_comm]
  simp [h]

theorem sine_partial (n : ℕ) (x : Cell 2) :
    cellPartial 1 (sine n) x = frequency n * wave n x := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) 1 x).mul_const (frequency n)).sin
  rw [cellPartial, show fderiv ℝ (sine n) x = _ from hd.fderiv]
  simp [wave, mul_comm]

theorem mean (n : ℕ) : (∫ x, wave n x ∂torusVolume 2) = 0 := by
  have h := (sine_test n).integral_partial 1
  simp only [sine_partial, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (frequency_pos n).ne'

theorem eigen (n : ℕ) (hψ : PeriodicTest ψ) :
    (∫ x, wave n x * cellPartial 1 (cellPartial 1 ψ) x ∂torusVolume 2) =
      -(frequency n) ^ 2 * ∫ x, wave n x * ψ x ∂torusVolume 2 := by
  have ha := (test n).parts (hψ.partial 1) 1
  have hb := (sine_test n).parts hψ 1
  simp only [wave_partial, if_true, sine_partial, mul_assoc, integral_const_mul] at ha hb
  rw [neg_eq_iff_eq_neg.mp ha.symm, neg_eq_iff_eq_neg.mp hb.symm]
  ring

theorem harmonic (n : ℕ) :
    cellPartial 1 (cellPartial 1 (wave n)) = fun x => -(frequency n)^2 * wave n x := by
  have he : cellPartial 1 (wave n) = fun x => -frequency n * sine n x := by
    ext x
    simp only [wave_partial, if_true]
  rw [he]
  funext x
  have hd := ((sine_test n).1.differentiable (by simp) x).hasFDerivAt.const_mul (-frequency n)
  rw [cellPartial, hd.fderiv]
  change -frequency n * cellPartial 1 (sine n) x = _
  rw [sine_partial]
  ring

theorem orthogonal (h : m ≠ n) :
    (∫ x, wave m x * wave n x ∂torusVolume 2) = 0 := by
  have ha := eigen m (test n)
  rw [harmonic] at ha
  simp only [mul_left_comm (wave m _) (-_ : ℝ), integral_const_mul] at ha
  have hn : -(frequency n)^2 ≠ -(frequency m)^2 := by
    intro he
    apply h
    exact frequency_strict.injective
      ((sq_eq_sq₀ (frequency_pos m).le (frequency_pos n).le).mp (neg_injective he).symm)
  exact (mul_eq_mul_right_iff.mp ha).resolve_left hn

theorem second (n : ℕ) :
    (∫ x, wave n x * wave n x ∂torusVolume 2) = 1 / 2 := by
  have h := (sine_test n).parts (test n) 1
  simp only [sine_partial, wave_partial, if_true, mul_left_comm (sine n _) (-frequency n),
    mul_assoc, integral_const_mul] at h
  rw [neg_mul, neg_neg] at h
  have he := mul_left_cancel₀ (frequency_pos n).ne' h
  have hs (x : Cell 2) : wave n x * wave n x + sine n x * sine n x = 1 := by
    rw [add_comm, ← sq, ← sq]
    exact sin_sq_add_cos_sq _
  have hi := integral_add ((test n).integrable_mul_right (test n).integrable)
    ((sine_test n).integrable_mul_right (sine_test n).integrable)
  simp [hs, ← he] at hi
  linarith

end Checks.Lacunary

end JabinWang
