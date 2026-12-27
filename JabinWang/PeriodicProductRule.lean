import JabinWang.TorusSobolev
import JabinWang.CoordinateKernel

/-!
# Multiplication by smooth periodic functions on coordinate sections and weak derivatives
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} {f : Cell d → ℝ} {r : ℝ}

variable {g u : Cell d → ℝ} {j : Fin d}

theorem PeriodicTest.product (hf : PeriodicTest f) (hg : PeriodicTest g) :
    PeriodicTest (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun b x => by simp only [hf.2 b x, hg.2 b x]⟩

theorem PeriodicTest.product_partial (hf : PeriodicTest f) (hg : PeriodicTest g) (j : Fin d) :
    cellPartial j (fun x => f x * g x) =
      fun x => cellPartial j f x * g x + f x * cellPartial j g x := by
  funext x
  simp only [cellPartial, fderiv_fun_mul (hf.1.differentiable (by simp) x)
    (hg.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem TorusPartial.mul_test (h : TorusPartial f g j) (hf : Integrable f (torusVolume d))
    (hg : Integrable g (torusVolume d)) (hu : PeriodicTest u) :
    TorusPartial (fun x => f x * u x) (fun x => g x * u x + f x * cellPartial j u x) j := by
  intro φ hφ
  have he := h _ (hu.product hφ)
  rw [hu.product_partial hφ j] at he
  simp only [mul_add, ← mul_assoc] at he
  have hi := hφ.integrable_mul_right (hu.integrable_mul_right hg)
  have hk := hφ.integrable_mul_right ((hu.partial j).integrable_mul_right hf)
  have hl := (hφ.partial j).integrable_mul_right (hu.integrable_mul_right hf)
  rw [integral_add hk hl] at he
  simp only [add_mul]
  rw [integral_add hi hk, he]
  ring

theorem CoordinateL1.mul_test {B C : ℝ} (hf : CoordinateL1 f j B)
    (hu : PeriodicTest u) (hb : ∀ x, |u x| ≤ C) :
    CoordinateL1 (fun x => f x * u x) j (C * B) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hm := hf.measurable.mul hu.1.continuous.measurable
  have hi (x : Cell d) : Integrable (coordinateSection (fun y => f y * u y) j x)
      (volume.restrict (Ico 0 1)) :=
    ((hf.lines x).norm.const_mul C).mono'
      (hm.comp (measurable_update x)).aestronglyMeasurable (ae_of_all _ fun s => by
        simp only [coordinateSection, norm_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  refine ⟨hm, fun b x => congrArg₂ (· * ·) (hf.periodic b x) (hu.2 b x), hi, fun x => ?_⟩
  refine (integral_mono (hi x).norm ((hf.lines x).norm.const_mul C) (fun s => ?_)).trans ?_
  · simp only [coordinateSection, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.bound x) hc

end

end JabinWang
