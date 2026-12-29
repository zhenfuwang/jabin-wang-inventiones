import JabinWang.JFA.KineticScheme

/-!
# Uniform Taylor estimates for compact smooth tests

The constants are independent of the base point and of the direction.
The cubic estimate will control the error after taking the expectation
over all noise directions, including in the zero diffusion case.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff
open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

theorem test_bound (hd : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd.continuous
  exact ⟨C,(norm_nonneg _).trans (hC 0),hC⟩

theorem test_lip (hd : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C,hC,h⟩ := test_bound (hd.fderiv_right (m := ∞) (by simp)) (hs.fderiv ℝ)
  exact ⟨C,hC,fun x y => (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) (fun z _ => h z) (mem_univ x) (mem_univ y)⟩

theorem test_linear (hd : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z, ‖f (x+z) - f x - fderiv ℝ f x z‖ ≤ C * ‖z‖^2 := by
  obtain ⟨C,hC,h⟩ := test_lip (hd.fderiv_right (m := ∞) (by simp)) (hs.fderiv ℝ)
  refine ⟨C,hC,fun x z => ?_⟩
  have ha := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => hd.differentiable (by simp) u)
    (fun u hu => (h x u).trans (mul_le_mul_of_nonneg_left
      (show ‖u - x‖ ≤ ‖z‖ by simpa [mem_closedBall,dist_eq_norm] using hu) hC))
    (mem_closedBall_self (norm_nonneg _))
    (show x+z ∈ closedBall x ‖z‖ by simp [mem_closedBall,dist_eq_norm])
  simpa [sq,mul_assoc] using ha

theorem test_quadratic {φ : E → ℝ} (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z, |φ (x+z) - φ x - fderiv ℝ φ x z -
      fderiv ℝ (fderiv ℝ φ) x z z / 2| ≤ C * ‖z‖^3 := by
  obtain ⟨C,hC,h⟩ := test_linear (hd.fderiv_right (m := ∞) (by simp)) (hs.fderiv ℝ)
  refine ⟨C,hC,fun x z => ?_⟩
  let a := fderiv ℝ φ x z
  let b := fderiv ℝ (fderiv ℝ φ) x z z
  let g := fun t : ℝ => φ (x+t • z) - t*a - t^2*(b/2)
  let g' := fun t : ℝ => fderiv ℝ φ (x+t • z) z - a - t*b
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have ht : HasDerivAt (fun u : ℝ => x + u • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    have ha := (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
    convert (ha.sub ((hasDerivAt_id' t).mul_const a)).sub
      (((hasDerivAt_id' t).pow 2).mul_const (b/2)) using 1
    simp [g']
    ring
  have hb (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖g' t‖ ≤ C * ‖z‖^3 := by
    let L := fderiv ℝ φ (x+t • z) - fderiv ℝ φ x - fderiv ℝ (fderiv ℝ φ) x (t • z)
    have he : g' t = L z := by simp [L,g',a,b]
    rw [he]
    have ht' : ‖t • z‖ ≤ ‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    refine (L.le_opNorm z).trans ?_
    calc
      _ ≤ C * ‖z‖^2 * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (h x (t • z)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ht' 2) hC)
      _ = _ := by ring
  have hr := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) hb
  simpa [g,a,b,Real.norm_eq_abs,sub_sub,add_assoc,add_left_comm,add_comm] using hr


end
end JabinWang.JFA.Split
