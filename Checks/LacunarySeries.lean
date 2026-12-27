import Checks.LacunaryModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A positive heat evolution with a uniform spatial Lipschitz bound
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


noncomputable def gain (n : ℕ) : ℝ := (1/4) * (1/8)^n

noncomputable def amplitude (σ t : ℝ) (n : ℕ) :=
  gain n * exp (-(frequency n) ^ 2 * σ * max t 0)

noncomputable def mode (σ t : ℝ) (n : ℕ) (x : Cell 2) := amplitude σ t n * wave n x

noncomputable def density (σ t : ℝ) (x : Cell 2) := 1 + ∑' n, mode σ t n x

theorem gain_pos (n : ℕ) : 0 < gain n := by unfold gain; positivity

theorem gains : HasSum gain (2 / 7) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1:ℝ)/8 < 1)).mul_left (1/4) using 1
  norm_num

theorem gradients : HasSum (fun n => gain n * frequency n) π := by
  have he (n : ℕ) : gain n * frequency n = (π/2) * (1/2)^n := by
    unfold gain frequency
    rw [show (1:ℝ)/2 = 1/8 * 4 by norm_num, mul_pow]
    ring
  simp only [he]
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (π/2) using 1
  ring

theorem amplitude_pos (σ t : ℝ) (n : ℕ) : 0 < amplitude σ t n :=
  mul_pos (gain_pos _) (exp_pos _)

theorem amplitude_bound (hσ : 0 ≤ σ) (t : ℝ) (n : ℕ) : |amplitude σ t n| ≤ gain n := by
  rw [abs_of_pos (amplitude_pos _ _ _)]
  exact mul_le_of_le_one_right (gain_pos n).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) hσ) (le_max_right _ _)))

theorem mode_bound (hσ : 0 ≤ σ) (t : ℝ) (n : ℕ) (x : Cell 2) :
    ‖mode σ t n x‖ ≤ gain n := by
  rw [Real.norm_eq_abs, mode, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (amplitude_bound hσ t n)

theorem series (hσ : 0 ≤ σ) (t : ℝ) (x : Cell 2) :
    Summable (fun n => mode σ t n x) :=
  gains.summable.of_norm_bounded fun n => mode_bound hσ t n x

theorem limits (hσ : 0 ≤ σ) (t : ℝ) (x : Cell 2) :
    1 / 2 ≤ density σ t x ∧ ‖density σ t x‖ ≤ 3 / 2 := by
  have h := (norm_tsum_le_tsum_norm (series hσ t x).norm).trans
    (((series hσ t x).norm.tsum_le_tsum (fun n => mode_bound hσ t n x)
      gains.summable).trans_eq gains.tsum_eq)
  rw [Real.norm_eq_abs] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold density
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith
  constructor <;> linarith

theorem continuous (hσ : 0 ≤ σ) : Continuous (Function.uncurry (density σ)) := by
  refine continuous_const.add (continuous_tsum
    (f := fun n (z : ℝ × Cell 2) => mode σ z.1 n z.2)
    (fun n => ?_) gains.summable (fun n z => mode_bound hσ _ _ _))
  unfold mode amplitude wave
  fun_prop

theorem periodic (σ t : ℝ) (b : Fin 2 → ℤ) :
    Function.Periodic (density σ t) (fun i => (b i : ℝ)) := by
  intro x
  simp only [density, mode, (test _).2 b x]

theorem cosine_distance (x y : ℝ) : |cos x - cos y| ≤ |x-y| := by
  rw [cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2)
    (abs_sin_le_one _)) abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by ring)

theorem lip (hσ : 0 ≤ σ) (t : ℝ) (x y : Cell 2) :
    dist (density σ t x) (density σ t y) ≤ π * dist x y := by
  rw [Real.dist_eq, density, density, add_sub_add_left_eq_sub, ← (series hσ t x).tsum_sub
    (series hσ t y), ← Real.norm_eq_abs]
  have hb (n) : ‖mode σ t n x - mode σ t n y‖ ≤ gain n * frequency n * dist x y := by
    rw [mode, mode, ← mul_sub, Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul (amplitude_bound hσ _ _) ?_ (abs_nonneg _) (gain_pos n).le
    refine (cosine_distance _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos (frequency_pos n), mul_comm]
    exact mul_le_mul_of_nonneg_left (show |x 1 - y 1| ≤ dist x y by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist x y 1) (frequency_pos n).le
  have he := gradients.mul_right (dist x y)
  exact (norm_tsum_le_tsum_norm ((series hσ t x).sub (series hσ t y)).norm).trans
    ((((series hσ t x).sub (series hσ t y)).norm.tsum_le_tsum hb he.summable).trans_eq he.tsum_eq)

end Checks.Lacunary

end JabinWang
