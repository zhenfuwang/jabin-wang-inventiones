import JabinWang.VortexCorrection

/-!
# Cancellation in the transverse coordinate

A rotated radial vector field has zero mean in each component. The
cancellation persists when multiplied by a profile depending only
on the longitudinal coordinate. This includes singular fields whenever
the tested product is integrable.
-/

namespace JabinWang.Vortex
open MeasureTheory Set

theorem odd_circle (g : ℝ → ℝ) (ho : ∀ s, g (-s) = -g s) :
    (∫ r in Ico (0 : ℝ) 1, g (centered r)) = 0 := by
  have hp : Function.Periodic (fun r => g (centered r)) 1 :=
    fun r => congrArg g (centered_one r)
  rw [integral_centered hp]
  refine (integral_congr_ae (g := g) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    exact congrArg g (centered_eq hr)
  rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have he := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := 1 / 2) g
  simp only [ho, intervalIntegral.integral_neg, neg_neg] at he
  linarith only [he]

noncomputable def rotatedRadial (b : ℝ → ℝ) (i : Fin 2) (x : Cell 2) :=
  rotation i * x (other i) * b (squareRadius x)

theorem rotatedRadial_cancel (b : ℝ → ℝ) (i : Fin 2) (q : ℝ → ℝ)
    (hi : Integrable (fun x => lift (rotatedRadial b i) x * q (x i)) (torusVolume 2)) :
    (∫ x, lift (rotatedRadial b i) x * q (x i) ∂torusVolume 2) = 0 := by
  rw [torus_integral_coord (n := 1) hi (other i)]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (other_ne i).symm
  let g := fun s => rotation i * s * b (s ^ 2 + centered (y l) ^ 2) * q (y l)
  have hg : ∀ s, g (-s) = -g s := by
    intro s
    simp only [g, neg_sq, mul_neg, neg_mul]
  have he (s : ℝ) :
      lift (rotatedRadial b i) ((other i).insertNth (α := fun _ => ℝ) s y) *
        q ((other i).insertNth (α := fun _ => ℝ) s y i) = g (centered s) := by
    have hcoord : (other i).insertNth (α := fun _ => ℝ) s y i = y l :=
      (congrArg ((other i).insertNth (α := fun _ => ℝ) s y) hl.symm).trans
        (Fin.insertNth_apply_succAbove _ _ _ _)
    rw [lift, rotatedRadial, radius_split (other i), other_other]
    simp only [g, displacement, Fin.insertNth_apply_same, hcoord]
  simp only [he]
  exact odd_circle g hg

theorem rotatedRadial_mean {b : ℝ → ℝ} (i : Fin 2)
    (hi : Integrable (lift (rotatedRadial b i)) (torusVolume 2)) :
    (∫ x, lift (rotatedRadial b i) x ∂torusVolume 2) = 0 := by
  simpa using rotatedRadial_cancel b i (fun _ => 1) (hi.mul_const 1)

end JabinWang.Vortex
