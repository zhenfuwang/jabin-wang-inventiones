import JabinWang.PeriodicPath
import JabinWang.PeriodicFlux

/-!
# Bounds at a fixed smoothing scale
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

theorem generator_bound (hb : ∀ a, JointPeriodicTest (b a)) (σ : ℝ)
    (hf : JointPeriodicTest φ) :
    ∃ C, ∀ x y, |generator b σ (fun z => φ (x-z)) y| ≤ C := by
  obtain ⟨L,hL⟩ := (lap_test hf).2.2
  choose B hB using fun a => (hb a).2.2
  choose D hD using fun a => (grad_test hf a).2.2
  refine ⟨|σ| * L + ∑ a, B a * D a, fun x y => ?_⟩
  simp only [generator,lap_reflect hf,transport,grad_reflect hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_neg]
  exact mul_le_mul (hB a _) (hD a _) (abs_nonneg _) ((abs_nonneg _).trans (hB a y))

noncomputable def smoothed (φ : Config N d → ℝ) (ρ : ℝ → Config N d → ℝ) (t : ℝ) :=
  convolve φ (ρ t)

noncomputable def speed (φ : Config N d → ℝ) (ρ : ℝ → Config N d → ℝ)
    (b : Axis N d → Config N d → ℝ) (σ t : ℝ) :=
  forward σ (smoothed φ ρ t) (current φ (ρ t) b)

/-- The regularized law and its flux solve the spatially smooth equation
on the interior of the full time interval. -/
theorem Equation.path (h : Equation ρ b σ T) (hf : JointPeriodicTest φ) :
    Path (smoothed φ ρ) (speed φ ρ b σ) T := by
  have hu (s) (hs : s ∈ Icc 0 T) := convolve_test hf (h.integrable hs)
  refine ⟨hu,fun s hs => forward_test _ (hu _ hs) (current_test hf (h.integrable hs) h.smooth),
    fun x => h.trace _ (hf.reflect x),fun _ hs => h.derivative_convolve hf hs,?_⟩
  obtain ⟨A,hA⟩ := hf.2.2
  obtain ⟨C,hC⟩ := generator_bound h.smooth σ hf
  refine ⟨max A C,fun s hs x => ⟨(convolve_bound (h.nonneg s hs) (h.mass s hs) hA x).trans
    (le_max_left _ _),?_⟩⟩
  unfold speed smoothed
  rw [← generator_convolve hf (h.integrable hs) h.smooth, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.integrable hs).mul_const C)
    (ae_of_all _ fun y => ?_)).trans ?_
  · rw [norm_mul,Real.norm_of_nonneg (h.nonneg s hs y),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC x y) (h.nonneg s hs y)
  rw [integral_mul_const,h.mass s hs,one_mul]
  exact le_max_right _ _

end PeriodicFlow

end JabinWang
