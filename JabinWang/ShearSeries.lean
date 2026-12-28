import JabinWang.ShearCharacters

/-!
# Fourier reconstruction for finite measures with summable coefficients
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology ComplexConjugate RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

open UnitAddTorus

def series (μ : Measure (Cell m)) (y : Cell m) :=
  ∑' n : Fin m → ℤ, coeff μ n * mode (-n) y

def reconstructed (μ : Measure (Cell m)) (y : Cell m) := (series μ y).re

variable {μ : Measure (Cell m)} {bnd : (Fin m → ℤ) → ℝ}

theorem real_series (μ : Measure (Cell m)) (y : Cell m) :
    ↑(reconstructed μ y) = series μ y := by
  apply Complex.conj_eq_iff_re.mp
  unfold series
  rw [Complex.conj_tsum]
  refine (tsum_congr fun n => ?_).trans
    ((Equiv.neg (Fin m → ℤ)).tsum_eq (fun n => coeff μ n * mode (-n) y))
  rw [map_mul,← coeff_neg,← mode_neg]
  rfl

theorem term_bound (hb : ∀ n, ‖coeff μ n‖ ≤ bnd n) (n : Fin m → ℤ) (y : Cell m) :
    ‖coeff μ n * mode (-n) y‖ ≤ bnd n := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mode_bound _ _)).trans (hb n)

theorem reconstructed_continuous (hs : Summable bnd) (hb : ∀ n, ‖coeff μ n‖ ≤ bnd n) :
    Continuous (reconstructed μ) :=
  Complex.continuous_re.comp (continuous_tsum
    (fun _ => continuous_const.mul (mode_continuous _)) hs (term_bound hb))

theorem reconstructed_bound (hs : Summable bnd) (hb : ∀ n, ‖coeff μ n‖ ≤ bnd n)
    (y : Cell m) : ‖reconstructed μ y‖ ≤ ∑' n, bnd n := by
  rw [← Complex.norm_real,real_series,series]
  have ht := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => term_bound hb n y) hs
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun n => term_bound hb n y) hs)

theorem series_pair (hs : Summable bnd) (hb : ∀ n, ‖coeff μ n‖ ≤ bnd n)
    (n : Fin m → ℤ) :
    (∫ y, (reconstructed μ y : ℂ) * mode n y ∂torusVolume m) = coeff μ n := by
  let F := fun (j : Fin m → ℤ) (y : Cell m) => coeff μ j * mode (n - j) y
  have hi (j : Fin m → ℤ) : Integrable (F j) (torusVolume m) :=
    (mode_integrable _ _).const_mul _
  have hsum : Summable (fun j => ∫ y, ‖F j y‖ ∂torusVolume m) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hs
    intro j
    refine (integral_mono (hi j).norm (integrable_const (bnd j)) fun y => ?_).trans_eq
      (by simp)
    dsimp only [F]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mode_bound _ _)).trans (hb j)
  have he (y : Cell m) : (reconstructed μ y : ℂ) * mode n y = ∑' j, F j y := by
    rw [real_series,series,← tsum_mul_right]
    exact tsum_congr fun j => by rw [mul_assoc,mul_comm (mode _ _),mode_sub]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  have hz (j) : (∫ y, F j y ∂torusVolume m) = if n = j then coeff μ j else 0 := by
    unfold F
    rw [integral_const_mul,← coeff,coeff_volume]
    simp only [sub_eq_zero,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single n (fun j hj => (hz j).trans (if_neg (Ne.symm hj))),hz,if_pos rfl]

end

end Shear

end JabinWang
