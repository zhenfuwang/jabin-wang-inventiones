import JabinWang.ShearWeak

/-!
# Domination of the rescaled transverse heat tests
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {s : ℝ} {η : ℝ → ℝ}

theorem heat_continuous (σ : ℝ) {u : Cell m → ℝ} (hu : PeriodicTest u)
    (hη : ContDiff ℝ ∞ η) :
    Continuous (fun z : ℝ × Cell m => heat σ u η z.1 z.2) :=
  ((hu.1.continuous.comp continuous_snd).mul
    ((hη.continuous_deriv (by simp)).comp continuous_fst)).add
    (continuous_const.mul ((lap_continuous hu.1).comp continuous_snd |>.mul
      (hη.continuous.comp continuous_fst)))

theorem heat_away (hr : 0 < r) (hr' : r ≤ 1) {y : Cell m} (hy : y ∈ testCell m)
    (hz : r / 4 < radius y) (σ : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    heat σ (cutoff m r) η t y = 0 := by
  simp [heat,cutoff_zero hr hr' hz.le,lap_away hr hr' hy hz]

theorem scale_identity (a : ℝ) (hr : 0 < r) :
    r ^ ((2:ℝ) - a) * (r⁻¹ ^ 2) = r ^ (-a) := by
  rw [sub_eq_add_neg,rpow_add hr,Real.rpow_two,inv_pow]
  field_simp

/-- A finite moment of the power singularity dominates the full
rescaled heat operator. No spatial derivative of a solution occurs. -/
theorem heat_bound (m : ℕ) (ha : 0 ≤ a) (σ s : ℝ) (hη : ContDiff ℝ ∞ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ y ∈ testCell m, 0 < radius y →
      ∀ t ∈ Icc 0 s,
        ‖r ^ ((2:ℝ) - a) * heat σ (cutoff m r) η t y‖ ≤ C * power a y := by
  obtain ⟨L,hL,hΔ⟩ := lap_bound m
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    hη.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    (hη.continuous_deriv (by simp)).continuousOn
  let C := |D| + |σ| * (L * |B|)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun r hr y hy hp t ht => ?_⟩
  rcases lt_or_ge (r / 4) (radius y) with hz | hz
  · rw [heat_away hr.1 hr.2 hy hz,mul_zero,norm_zero]
    exact mul_nonneg hC (power_nonneg _ _)
  have hu : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ (one_le_inv₀ hr.1 |>.mpr hr.2)
  have h₁ : ‖cutoff m r y * deriv η t‖ ≤ r⁻¹ ^ 2 * |D| := by
    rw [norm_mul]
    exact mul_le_mul ((cutoff_bound hr.1 hr.2 y).trans hu)
      ((hD t ht).trans (le_abs_self _)) (norm_nonneg _) (sq_nonneg _)
  have h₂ : ‖σ * (lap (cutoff m r) y * η t)‖ ≤ |σ| * (r⁻¹ ^ 2 * L * |B|) := by
    rw [norm_mul,norm_mul,Real.norm_eq_abs σ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hΔ r hr y hy)
      ((hB t ht).trans (le_abs_self _)) (norm_nonneg _) (by positivity)) (abs_nonneg _)
  have hb : ‖heat σ (cutoff m r) η t y‖ ≤ r⁻¹ ^ 2 * C := by
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    unfold C
    ring
  have hw : r ^ (-a) ≤ power a y :=
    rpow_le_rpow_of_nonpos hp (by linarith [hr.1]) (neg_nonpos.mpr ha)
  rw [norm_mul,Real.norm_of_nonneg (rpow_nonneg hr.1.le _)]
  refine (mul_le_mul_of_nonneg_left hb (rpow_nonneg hr.1.le _)).trans ?_
  rw [← mul_assoc,scale_identity _ hr.1,mul_comm]
  exact mul_le_mul_of_nonneg_left hw hC

end

end Shear

end JabinWang
