import Checks.LacunaryClassical

/-!
# Two modes with a common first harmonic
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

/-- Keep the first wave fixed and vary only the second. -/
noncomputable def coeff (a t : ℝ) (n : ℕ) :=
  (if n = 0 then 1 else a) * weight 1 t n

noncomputable def profile (a t : ℝ) (x : Cell 2) :=
  1 + ∑ n ∈ Finset.range 2, coeff a t n * wave n x

noncomputable def reference (t : ℝ) := profile 0 t

noncomputable def size (N : ℕ) := 1 / √N

noncomputable def bias (a s : ℝ) := a * weight 1 s 1

theorem size_pos (hN : 0 < N) : 0 < size N := by unfold size; positivity

theorem size_le (hN : 0 < N) : size N ≤ 1 :=
  div_le_one_of_le₀ (one_le_sqrt.mpr (by exact_mod_cast hN)) (sqrt_nonneg _)

theorem size_sq (N : ℕ) : size N ^ 2 = 1 / N := by
  rw [size, div_pow, one_pow, sq_sqrt (Nat.cast_nonneg _)]

theorem profile_eq (a t : ℝ) (x : Cell 2) :
    profile a t x = 1 + weight 1 t 0 * wave 0 x + (a * weight 1 t 1) * wave 1 x := by
  simp [profile, Finset.sum_range_succ, coeff, add_assoc]

theorem reference_eq (t : ℝ) (x : Cell 2) :
    reference t x = 1 + weight 1 t 0 * wave 0 x := by
  simp [reference, profile_eq]

theorem smooth (ha : 0 ≤ a) (hb : a ≤ 1) (T : ℝ) :
    SmoothReference (profile a) T (1/2) := by
  refine ⟨?_, fun t m x => ?_, fun t ht x => ?_, fun t _ => ?_⟩
  · refine contDiff_const.add (ContDiff.sum
      (f := fun n (z : ℝ × Cell 2) => coeff a z.1 n * wave n z.2)
      (s := Finset.range 2) fun n _ => ?_)
    unfold coeff weight wave
    fun_prop
  · simp only [profile, (test _).2 m x]
  · have he : profile a t x = (1-a) * truncation 1 1 t x + a * truncation 2 1 t x := by
      simp only [profile_eq, truncation, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    rw [he]
    have h1 := (trunc_bounds zero_le_one ht.1 1 x).1
    have h2 := (trunc_bounds zero_le_one ht.1 2 x).1
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left h2 ha]
  · have hi (n : ℕ) (_ : n ∈ Finset.range 2) :=
      (test n).integrable.const_mul (coeff a t n)
    unfold profile
    rw [integral_add (integrable_const _) (integrable_finset_sum _ hi), integral_finset_sum _ hi]
    simp [integral_const_mul, mean]

theorem profile_test (ha : 0 ≤ a) (hb : a ≤ 1) (s : ℝ) : PeriodicTest (profile a s) :=
  (smooth ha hb s).slice s

theorem coeff_partial (a s : ℝ) (j : Fin 2) :
    cellPartial j (profile a s) =
      fun x => ∑ n ∈ Finset.range 2, coeff a s n * cellPartial j (wave n) x := by
  rw [← partial_sum j test]
  ext x
  unfold cellPartial profile
  rw [fderiv_const_add]

theorem horizontal (a s : ℝ) : cellPartial 0 (profile a s) = 0 := by
  ext x
  simp [coeff_partial, wave_partial]

theorem profile_vertical (a s : ℝ) (x : Cell 2) :
    cellPartial 1 (profile a s) x =
      weight 1 s 0 * (-frequency 0 * sine 0 x) +
      a * weight 1 s 1 * (-frequency 1 * sine 1 x) := by
  simp [coeff_partial, Finset.sum_range_succ, coeff, wave_partial, add_comm]

end JabinWang.Checks.TwoModes
