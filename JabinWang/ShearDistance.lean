import JabinWang.ShearPower
import JabinWang.PeriodicWaves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A smooth square distance adapted to the shear pole
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

/-- A trigonometric replacement for the nonsmooth square of the
sup distance to the center of the torus. -/
def square (y : Cell m) := ∑ j, (1 + cosine j y)

theorem square_test (m : ℕ) : PeriodicTest (square (m := m)) := by
  refine ⟨ContDiff.sum fun j _ => contDiff_const.add (cosine_test j).1,fun z x => ?_⟩
  exact Finset.sum_congr rfl fun j _ => congrArg (1 + ·) ((cosine_test j).2 z x)

theorem square_nonneg (y : Cell m) : 0 ≤ square y :=
  Finset.sum_nonneg fun j _ => by linarith [(abs_le.mp (cosine_bound j y)).1]

theorem square_le (y : Cell m) : square y ≤ 2 * m := by
  have h : square y ≤ ∑ _ : Fin m, (2:ℝ) :=
    Finset.sum_le_sum fun j _ => by linarith [(abs_le.mp (cosine_bound j y)).2]
  simpa [mul_comm] using h

theorem component (y : Cell m) (j : Fin m) :
    1 + cosine j y = 2 * Real.sin (π * (y + offset m) j) ^ 2 := by
  let x := π * (y + offset m) j
  have h : y j * k = 2 * x + π := by simp only [x,k,offset,Pi.add_apply]; ring
  rw [cosine,h,Real.cos_add_pi,Real.cos_two_mul']
  unfold x
  linarith [Real.sin_sq_add_cos_sq (π * (y + offset m) j)]

theorem component_lower (y : Cell m) (hy : y ∈ testCell m) (j : Fin m) :
    ‖(y + offset m) j‖ ^ 2 ≤ 1 + cosine j y := by
  let x := (y + offset m) j
  have hx : |x| ≤ 1 / 2 := by
    have he := (norm_le_pi_norm (y + offset m) j).trans
      ((radius_eq hy).symm.trans_le (radius_le y))
    exact he
  have hπ := Real.pi_pos
  have ha : |π * x| ≤ π / 2 := by
    rw [abs_mul,abs_of_pos hπ]
    linarith [mul_le_mul_of_nonneg_left hx hπ.le]
  have hs := Real.mul_abs_le_abs_sin ha
  rw [abs_mul,abs_of_pos hπ,← mul_assoc,div_mul_cancel₀ _ hπ.ne'] at hs
  rw [component,Real.norm_eq_abs]
  change |x| ^ 2 ≤ 2 * Real.sin (π * x) ^ 2
  nlinarith [sq_le_sq' (by linarith [abs_nonneg x] : -|Real.sin (π*x)| ≤ 2*|x|) hs,
    sq_abs (Real.sin (π*x)),sq_nonneg |x|]

theorem square_lower {y : Cell m} (hy : y ∈ testCell m) :
    radius y ^ 2 ≤ square y := by
  have hh (j : Fin m) : ‖(y + offset m) j‖ ^ 2 ≤ square y :=
    (component_lower y hy j).trans (Finset.single_le_sum
      (f := fun i => 1 + cosine i y)
      (fun i _ => by linarith [(abs_le.mp (cosine_bound i y)).1]) (Finset.mem_univ j))
  rw [radius_eq hy]
  refine (Real.le_sqrt (norm_nonneg _) (square_nonneg y)).mp ?_
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
    (Real.le_sqrt (norm_nonneg _) (square_nonneg y)).mpr (hh j)

def distanceFactor (m : ℕ) := 2 * m * π ^ 2

theorem factor_pos (hm : 0 < m) : 0 < distanceFactor m := by
  unfold distanceFactor
  positivity

theorem square_upper {y : Cell m} (hy : y ∈ testCell m) :
    square y ≤ distanceFactor m * radius y ^ 2 := by
  calc
    square y ≤ ∑ _ : Fin m, 2 * (π ^ 2 * radius y ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [component]
      have hv := Real.sin_sq_le_sq (x := π * (y + offset m) j)
      rw [mul_pow] at hv
      have hw := (norm_le_pi_norm (y + offset m) j).trans_eq (radius_eq hy).symm
      rw [Real.norm_eq_abs] at hw
      exact mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (hw.trans (le_abs_self _))) (sq_nonneg _))) (by norm_num)
    _ = _ := by simp [distanceFactor]; ring

end

end Shear

end JabinWang
