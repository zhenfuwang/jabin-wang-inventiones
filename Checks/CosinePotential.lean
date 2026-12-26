import Checks.GibbsDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A nonzero Gibbs force for every particle number greater than one

Displace one particle and keep all others at the origin. The row
contains N-1 equal contributions and one zero diagonal entry. The
cosine potential gives an explicit nonzero force at a quarter turn.
-/

namespace JabinWang.Checks
open Finset Real

variable {N d : ℕ} {W : Cell d → ℝ}

theorem PairPotential.displaced (h : PairPotential W) (i : Fin N) (j : Fin d) (a : Cell d) :
    particleRow (gibbsKernel W j) i (0, Pi.single i a) =
      ((N : ℝ) - 1) * gibbsKernel W j a / N := by
  let k := gibbsKernel W j
  let z : Fin N → Cell d := Pi.single i a
  have he (l : Fin N) : k (z i - z l) =
      k a - (if l = i then k a else 0) := by
    by_cases hl : l = i
    · simp [hl, k, h.kernel_zero]
    · simp [z, hl]
  change (∑ l, k (z i - z l)) / N = _
  simp only [he, sum_sub_distrib]
  simp [sub_one_mul, k]

theorem PairPotential.nonzero (h : PairPotential W) (hN : 1 < N)
    (i : Fin N) (j : Fin d) (a : Cell d) (hk : gibbsKernel W j a ≠ 0) :
    jointPartial i j (gibbsDensity W) (Pi.single i a) ≠ 0 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  rw [h.density_partial, h.displaced]
  exact mul_ne_zero ((h.density N).positive _).ne'
    (div_ne_zero (mul_ne_zero (sub_pos.mpr hn).ne' hk) (zero_lt_one.trans hn).ne')

noncomputable def cosinePotential (j : Fin d) (x : Cell d) : ℝ := Real.cos (x j * (2 * π))

theorem cosine_pair (j : Fin d) : PairPotential (cosinePotential j) := by
  refine ⟨⟨((contDiff_apply ℝ ℝ j).mul contDiff_const).cos, fun a x => ?_⟩, fun x => ?_⟩
  · simp only [cosinePotential, Pi.add_apply, add_mul, Real.cos_add_int_mul_two_pi]
  · simp [cosinePotential]

theorem cosine_force (j : Fin d) (x : Cell d) :
    gibbsKernel (cosinePotential j) j x = -4 * π * Real.sin (x j * (2 * π)) := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) j x).mul_const (2 * π)).cos
  rw [gibbsKernel, cellPartial, show fderiv ℝ (cosinePotential j) x = _ from hd.fderiv]
  simp
  ring

theorem cosine_nonzero (hN : 1 < N) (i : Fin N) (j : Fin d) :
    jointPartial i j (gibbsDensity (cosinePotential j)) (Pi.single i (fun _ => 1 / 4)) ≠ 0 := by
  apply (cosine_pair j).nonzero hN
  rw [cosine_force, show 1 / 4 * (2 * π) = π / 2 by ring, Real.sin_pi_div_two]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') one_ne_zero

end JabinWang.Checks
