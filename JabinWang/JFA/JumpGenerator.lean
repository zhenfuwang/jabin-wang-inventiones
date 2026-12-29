import JabinWang.JFA.UniformTaylor
import JabinWang.JFA.JumpMoments

/-!
# Consistency of the random velocity generator
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff

variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {τ : ℝ}

theorem jump_generator (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hτ : 0 ≤ τ) (U D : ℝ) (a : J → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ x u : E, ‖u‖ ≤ U →
      (∀ σ, ‖jump a u h (amplitude τ h) σ‖ ≤ D * Real.sqrt h) →
      |(𝔼 σ, φ (x + jump a u h (amplitude τ h) σ)) - φ x -
        h * (fderiv ℝ φ x u + τ * ∑ j, fderiv ℝ (fderiv ℝ φ) x (a j) (a j))| ≤
          C * h * Real.sqrt h := by
  obtain ⟨L,hL,h⟩ := test_quadratic hd hs
  have h' : ContDiff ℝ ∞ (fderiv ℝ φ) := hd.fderiv_right (by simp)
  obtain ⟨H,hH,hB⟩ := test_bound (h'.fderiv_right (m := ∞) (by simp)) ((hs.fderiv ℝ).fderiv ℝ)
  refine ⟨L * |D|^3 + H * U^2 / 2,by positivity,fun t ht ht' x u hu hb => ?_⟩
  let z := jump a u t (amplitude τ t)
  let B := fderiv ℝ (fderiv ℝ φ) x
  let f := fun σ => φ (x+z σ) - φ x - fderiv ℝ φ x (z σ) - B (z σ) (z σ) / 2
  have ha : |𝔼 σ, f σ| ≤ L * |D|^3 * t * Real.sqrt t := by
    refine avg_error fun σ => (h x (z σ)).trans ?_
    have hx := (hb σ).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg t))
    calc
      _ ≤ L * (|D| * Real.sqrt t)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hx _) hL
      _ = _ := by rw [mul_pow,pow_succ (Real.sqrt t) 2,Real.sq_sqrt ht.le]; ring
  have hf : (𝔼 σ, φ (x+z σ)) - φ x -
      t * (fderiv ℝ φ x u + τ * ∑ j, B (a j) (a j)) =
      (𝔼 σ, f σ) + t^2 * B u u / 2 := by
    simp only [f,z,Finset.expect_sub_distrib,Fintype.expect_const,← Finset.expect_div,
      jump_mean,jump_variance]
    have hv := variance hτ ht
    linear_combination (∑ j, B (a j) (a j)) * hv
  have hu' := (norm_nonneg _).trans hu
  have hy : |B u u| ≤ H * U^2 := by
    rw [← Real.norm_eq_abs,sq,← mul_assoc]
    exact (B.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul (hB x) hu (norm_nonneg _) hH)
      hu (norm_nonneg _) (by positivity))
  rw [hf,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ t * Real.sqrt t * (H * U^2) / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (by rw [sq]; exact mul_le_mul_of_nonneg_left (small_step ht ht') ht.le)
        hy (abs_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by ring

omit [DecidableEq J] in
theorem jump_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (a : J → E) (u : E) (h r : ℝ) (σ : J → Bool) :
    A (jump a u h r σ) = jump (fun j => A (a j)) (A u) h r σ := by
  simp only [jump,map_add,map_smul,map_sum]


end
end JabinWang.JFA.Split
