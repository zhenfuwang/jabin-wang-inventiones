import JabinWang.ShearModes

/-!
# Summability of the Fourier multipliers at positive time
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}
theorem gaussian_one (ht : 0 < t) :
    Summable (fun n : ℤ => exp (-t * (k * n) ^ 2)) := by
  have hs : Summable (fun n : ℕ => exp (-t * (k * (n:ℝ)) ^ 2)) := by
    have hx := Real.summable_pow_mul_exp_neg_nat_mul 0 (mul_pos ht (sq_pos_of_pos k_pos))
    simp only [pow_zero,one_mul] at hx
    refine Summable.of_nonneg_of_le (fun n => (exp_pos _).le) (fun n => ?_) hx
    rw [exp_le_exp,mul_pow]
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    nlinarith only [mul_le_mul_of_nonneg_left hn (mul_pos ht (sq_pos_of_pos k_pos)).le]
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_natCast,Int.cast_neg,mul_neg,neg_sq,and_self] using hs

def heatMultiplier (t : ℝ) (n : Fin m → ℤ) := exp (-t * eigenvalue n)

theorem eigenvalue_nonneg (n : Fin m → ℤ) : 0 ≤ eigenvalue n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem multiplier_mono (hst : s ≤ t) (n : Fin m → ℤ) :
    heatMultiplier t n ≤ heatMultiplier s n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (eigenvalue_nonneg _))

theorem multiplier_summable (m : ℕ) (ht : 0 < t) :
    Summable (heatMultiplier (m := m) t) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    rw [← (Fin.consEquiv (n := m) (fun _ => ℤ)).summable_iff]
    have h := (gaussian_one ht).mul_of_nonneg ih
      (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply,heatMultiplier,eigenvalue,Fin.sum_univ_succ,frequency,
      Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mul_add,Real.exp_add]

def gaussianBound (m : ℕ) (t : ℝ) := ∑' n : Fin m → ℤ, heatMultiplier t n

theorem gaussianBound_nonneg (m : ℕ) (t : ℝ) : 0 ≤ gaussianBound m t :=
  tsum_nonneg fun _ => (exp_pos _).le

end

end Shear

end JabinWang
