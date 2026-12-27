import JabinWang.ConfigurationCalculus
import JabinWang.CompactAverage

/-!
# Convolution with smooth joint tests and differentiation of the result
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

/-- Convolution on the configuration torus. Only the test is required
to have a smooth lift. The density is integrated on one period. -/
noncomputable def convolve (φ p : Config N d → ℝ) (x : Config N d) :=
  ∫ y, p y * φ (x-y) ∂base N d

theorem convolve_test (hf : JointPeriodicTest φ) (hi : Integrable p (base N d)) :
    JointPeriodicTest (convolve φ p) := by
  have hd : ContDiff ℝ ∞ (fun z : Config N d × Config N d => φ (z.1 - z.2)) :=
    hf.1.comp (contDiff_fst.sub contDiff_snd)
  refine joint_of_periodic (CompactAverage.average_smooth isCompact_Icc (space_ae N d)
    hi hd) (fun a x => ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [add_sub_right_comm, hf.2.1 a]

theorem grad_convolve (hf : JointPeriodicTest φ) (hi : Integrable p (base N d))
    (a : Axis N d) : grad a (convolve φ p) = convolve (grad a φ) p := by
  let F := fun z : Config N d × Config N d => φ (z.1 - z.2)
  have hd : ContDiff ℝ ∞ F := hf.1.comp (contDiff_fst.sub contDiff_snd)
  funext x
  let v : Config N d := Pi.single a.1 (Pi.single a.2 1)
  refine (CompactAverage.average_direction isCompact_Icc (space_ae N d) hi hd x v).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hxy : HasFDerivAt (fun z : Config N d × Config N d => z.1 - z.2)
      (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _) (x,y) :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have he := (hf.1.differentiable (by simp) (x-y)).hasFDerivAt.comp (x,y) hxy
  have he' : fderiv ℝ F (x,y) = _ := he.fderiv
  simp [he', v, grad, jointPartial]

theorem convolve_sub (hf : JointPeriodicTest φ) (hi : Integrable p (base N d))
    (hj : Integrable q (base N d)) :
    convolve φ (p - q) = fun x => convolve φ p x - convolve φ q x := by
  funext x
  simp only [convolve,Pi.sub_apply, sub_mul]
  exact integral_sub ((hf.reflect x).weighted hi) ((hf.reflect x).weighted hj)

theorem convolve_congr (φ : Config N d → ℝ) (he : p =ᵐ[base N d] q) :
    convolve φ p = convolve φ q := by
  funext x
  exact integral_congr_ae (he.mul (ae_eq_refl _))

theorem convolve_bound (hp : ∀ y, 0 ≤ p y) (hm : ∫ y, p y ∂base N d = 1)
    {C : ℝ} (hb : ∀ y, |φ y| ≤ C) (x : Config N d) : |convolve φ p x| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_of_integral_eq_one hm).mul_const C)
    (ae_of_all _ fun y => ?_)).trans_eq (by rw [integral_mul_const, hm, one_mul])
  rw [norm_mul,Real.norm_of_nonneg (hp y),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb _) (hp y)

theorem convolve_nonneg (hf : ∀ y, 0 ≤ φ y) (hp : ∀ y, 0 ≤ p y) (x : Config N d) :
    0 ≤ convolve φ p x := integral_nonneg fun _ => mul_nonneg (hp _) (hf _)

end PeriodicFlow

end JabinWang
